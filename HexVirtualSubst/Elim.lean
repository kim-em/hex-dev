/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Substitution
public import HexVirtualSubst.Order
public import HexVirtualSubst.SimplifyTree

@[expose] public section

/-!
Budgeted elimination of the last coordinate and innermost-first quantifier
elimination.

`Kernel.elim` is the list-form eliminator, the entry point reduced by
`decide +kernel`. `elim` is the public `QF` wrapper: it encodes with
`QF.toKernel`, eliminates, and decodes with the arity-checking decoder.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula

/-- Resource limits, separate from Lean's heartbeats. Each applies to one
elimination step; a prefix receives the same limits at every step. -/
structure Budget where
  /-- Caps the number of test points per elimination, checked before substitution, and the
  length of a certificate trace. Zero skips Gauss pivot attempts. -/
  maxSteps : Nat := 100000
  /-- Caps the running node count of the folded disjuncts, skipping `false`, and the node count
  of the final formula. Also checks Gauss pivot outputs and certificate formulas. -/
  maxNodes : Nat := 1000000
  /-- Caps the running count of substituted atom terms and guard terms, and the term count of
  the final formula. For each attempted coordinate, it caps the sum of the work estimates for
  Gauss pivot substitutions that are performed. In certificate checking it caps the term count of
  each proposed output and intermediate replay formula, and the witness term count of each
  trace step. -/
  maxTerms : Nat := 1000000
  /-- When no valid plan coordinate is supplied for a prefix step, try the ranked candidates
  that pass the feasibility check if enabled, or the innermost binder if disabled. -/
  reorder : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Stable decline reasons. `replayBudget` and `certificateRejected` come only
from the certificate route. For `Kernel.qe`, the `coordinate` in `degreeExceeded` or
`pivotBudget` is the binder's coordinate in the original input matrix. -/
inductive Reason where
  /-- The first offending atom has degree `degree` in `coordinate`, above `bound`. The normalized
  formula has no Gauss pivot for that coordinate, or pivots were not tried (`maxSteps = 0`). -/
  | degreeExceeded (coordinate degree bound : Nat)
  /-- The coordinate has degree above two and a Gauss pivot, but each pivot exceeds the
  remaining work budget or produces a formula that exceeds the node or term budget. -/
  | pivotBudget (coordinate degree : Nat)
  /-- A formula is not valid at its arity, a result cannot be decoded, or a quantifier tree
  does not match its arity. -/
  | malformed
  /-- The elimination set has more test points than `maxSteps`. -/
  | stepBudget
  /-- The running node count of the folded disjuncts, skipping `false`, or the node count of the
  final formula exceeds `maxNodes`. -/
  | nodeBudget
  /-- The running count of substituted atom terms and guard terms, or the term count of the final
  formula, exceeds `maxTerms`. Substituted atom terms are counted before the surrounding
  connectives are folded. -/
  | termBudget
  /-- No binder of a block is estimated to fit the node and term budgets (`feasible`). -/
  | sizeEstimate
  /-- After the elimination and the trace replay succeed, comparing the proposal with the replay
  result needs a sign table of more than `maxRows` rows. -/
  | replayBudget
  /-- The number of proposals differs from the length of the prefix, a proposal fails its arity or
  budget checks, its trace does not replay, or the sign comparison finds a disagreement. -/
  | certificateRejected
  deriving DecidableEq, Repr, Inhabited

/-- Outcome of one elimination step. -/
inductive ElimResult (α : Type) where
  /-- The step succeeded with the output `ψ`. -/
  | success (ψ : α)
  /-- The step declined, for `reason`. -/
  | declined (reason : Reason)
  deriving DecidableEq, Repr

/-- A decline reason for coordinate `j`, the coordinate eliminated in its place. -/
def Reason.rename (j : Nat) : Reason → Reason
  | .degreeExceeded _ d b => .degreeExceeded j d b
  | .pivotBudget _ d => .pivotBudget j d
  | r => r

namespace Kernel

/-- The nodes a disjunct adds to a disjunction: none for `false`. -/
def addedNodes : Formula → Nat
  | .ff => 0
  | d => Formula.nodeCount d

/-- Whether `p` does not vanish identically in coordinate `n`: one of its
coefficients there is a nonzero constant. -/
def nonvanishing (n : Nat) (p : ListPoly) : Bool :=
  let q := ListPoly.quadratic n p
  [q.a, q.b, q.c].any fun c => match ListPoly.constVal? c with
    | some v => v != 0
    | none => false

/-- The finite roots of `p` in coordinate `n` whose guards do not fold to
`false`. -/
def rootPoints (n : Nat) (p : ListPoly) : List TestPoint :=
  (boundaries n p).filter fun t =>
    (match t.point with | .root _ => true | _ => false) && !isFalse t.guard

/-- The elimination set of coordinate `n` of `φ`. When an equation `p = 0` of
a top-level conjunct does not vanish identically in that coordinate, every
solution is a root of `p`, so its roots suffice (Weispfenning's restricted
elimination set); otherwise the guarded set `testPoints`. -/
def elimSet (n : Nat) (φ : Formula) : List TestPoint :=
  match (Gauss.equations false φ).find? (nonvanishing n) with
  | some p => rootPoints n p
  | none => testPoints n φ

/-- `substitute n t φ` with the terms of its atoms added to `terms`, or
`none` as soon as that sum exceeds `cap`. The terms of an atom are counted
before folding, which may later discard them. -/
def substituteWithin (n : Nat) (t : Point) (cap : Nat) :
    Formula → Nat → Option (Formula × Nat)
  | .atom p c, terms =>
    let f := (t.sign n p).cmp c
    let terms := terms + Formula.termCount f
    if cap < terms then none else some (f, terms)
  | .tt, terms => some (.tt, terms)
  | .ff, terms => some (.ff, terms)
  | .not p, terms =>
    match substituteWithin n t cap p terms with
    | some (f, terms) => some (mkNot f, terms)
    | none => none
  | .and p q, terms =>
    match substituteWithin n t cap p terms with
    | some (f, terms) =>
      match substituteWithin n t cap q terms with
      | some (g, terms) => some (mkAnd f g, terms)
      | none => none
    | none => none
  | .or p q, terms =>
    match substituteWithin n t cap p terms with
    | some (f, terms) =>
      match substituteWithin n t cap q terms with
      | some (g, terms) => some (mkOr f g, terms)
      | none => none
    | none => none
  | .iff p q, terms =>
    match substituteWithin n t cap p terms with
    | some (f, terms) =>
      match substituteWithin n t cap q terms with
      | some (g, terms) => some (mkIff f g, terms)
      | none => none
    | none => none

/-- `substituteWithin` over the pending work `todo` onto the results `rs`, threading the term
count, at constant native stack (`substituteWithinGo_visit`). -/
def substituteWithinGo (n : Nat) (t : Point) (cap : Nat) :
    List Formula.Build → List Formula → Nat → Option (Formula × Nat)
  | [], [], terms => some (.tt, terms)
  | [], r :: _, terms => some (r, terms)
  | .visit (.atom p c) :: todo, rs, terms =>
    let f := (t.sign n p).cmp c
    let terms := terms + Formula.termCount f
    if cap < terms then none else substituteWithinGo n t cap todo (f :: rs) terms
  | .visit .tt :: todo, rs, terms => substituteWithinGo n t cap todo (.tt :: rs) terms
  | .visit .ff :: todo, rs, terms => substituteWithinGo n t cap todo (.ff :: rs) terms
  | .visit (.not φ) :: todo, rs, terms =>
    substituteWithinGo n t cap (.visit φ :: .not :: todo) rs terms
  | .visit (.and φ ψ) :: todo, rs, terms =>
    substituteWithinGo n t cap (.visit φ :: .visit ψ :: .and :: todo) rs terms
  | .visit (.or φ ψ) :: todo, rs, terms =>
    substituteWithinGo n t cap (.visit φ :: .visit ψ :: .or :: todo) rs terms
  | .visit (.iff φ ψ) :: todo, rs, terms =>
    substituteWithinGo n t cap (.visit φ :: .visit ψ :: .iff :: todo) rs terms
  | .not :: todo, [], terms => substituteWithinGo n t cap todo [] terms
  | .not :: todo, r :: rs, terms => substituteWithinGo n t cap todo (mkNot r :: rs) terms
  | .and :: todo, [], terms | .and :: todo, [_], terms | .or :: todo, [], terms
  | .or :: todo, [_], terms | .iff :: todo, [], terms | .iff :: todo, [_], terms =>
    substituteWithinGo n t cap todo [] terms
  | .and :: todo, r :: s :: rs, terms => substituteWithinGo n t cap todo (mkAnd s r :: rs) terms
  | .or :: todo, r :: s :: rs, terms => substituteWithinGo n t cap todo (mkOr s r :: rs) terms
  | .iff :: todo, r :: s :: rs, terms =>
    substituteWithinGo n t cap todo (mkIff s r :: rs) terms
termination_by todo => (todo.map Formula.Build.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals try simp [Formula.Build.cost]
  all_goals first | omega | exact Formula.sizeOf_pos _

/-- A pending visit runs the substitution on `φ` with the incoming term count, pushes its formula
and continues with the returned count on success, and returns failure otherwise. -/
theorem substituteWithinGo_visit (n : Nat) (t : Point) (cap : Nat) :
    ∀ (φ : Formula) (todo : List Formula.Build) (rs : List Formula) (terms : Nat),
      substituteWithinGo n t cap (.visit φ :: todo) rs terms =
        match substituteWithin n t cap φ terms with
        | some (f, terms) => substituteWithinGo n t cap todo (f :: rs) terms
        | none => none
  | .atom p c, todo, rs, terms => by
    rw [substituteWithinGo]; simp only [substituteWithin]; split <;> rfl
  | .tt, _, _, _ | .ff, _, _, _ => by rw [substituteWithinGo]; rfl
  | .not φ, todo, rs, terms => by
    rw [substituteWithinGo, substituteWithinGo_visit n t cap φ]; simp only [substituteWithin]
    split <;> first | rfl | rw [substituteWithinGo]
  | .and φ ψ, todo, rs, terms | .or φ ψ, todo, rs, terms | .iff φ ψ, todo, rs, terms => by
    rw [substituteWithinGo, substituteWithinGo_visit n t cap φ]; simp only [substituteWithin]
    split
    · rw [substituteWithinGo_visit n t cap ψ]
      split <;> first | rfl | rw [substituteWithinGo]
    · rfl

/-- `substituteWithin`, recursing natively to depth `k` and handing the subformulas below it to
`substituteWithinGo` (`substituteWithinCut_eq`). -/
def substituteWithinCut (n : Nat) (t : Point) (cap : Nat) :
    Nat → @& Formula → Nat → Option (Formula × Nat)
  | 0, φ, terms => substituteWithinGo n t cap [.visit φ] [] terms
  | _ + 1, .atom p c, terms =>
    let f := (t.sign n p).cmp c
    let terms := terms + Formula.termCount f
    if cap < terms then none else some (f, terms)
  | _ + 1, .tt, terms => some (.tt, terms)
  | _ + 1, .ff, terms => some (.ff, terms)
  | k + 1, .not p, terms =>
    match substituteWithinCut n t cap k p terms with
    | some (f, terms) => some (mkNot f, terms)
    | none => none
  | k + 1, .and p q, terms =>
    match substituteWithinCut n t cap k p terms with
    | some (f, terms) =>
      match substituteWithinCut n t cap k q terms with
      | some (g, terms) => some (mkAnd f g, terms)
      | none => none
    | none => none
  | k + 1, .or p q, terms =>
    match substituteWithinCut n t cap k p terms with
    | some (f, terms) =>
      match substituteWithinCut n t cap k q terms with
      | some (g, terms) => some (mkOr f g, terms)
      | none => none
    | none => none
  | k + 1, .iff p q, terms =>
    match substituteWithinCut n t cap k p terms with
    | some (f, terms) =>
      match substituteWithinCut n t cap k q terms with
      | some (g, terms) => some (mkIff f g, terms)
      | none => none
    | none => none

/-- For every cutoff, both traversals add the term count of each atom's substituted comparison
formula before folding the connectives and fail if the updated count exceeds the cap at an
atom. -/
theorem substituteWithinCut_eq (n : Nat) (t : Point) (cap : Nat) :
    ∀ (k : Nat) (φ : Formula) (terms : Nat),
      substituteWithinCut n t cap k φ terms = substituteWithin n t cap φ terms
  | 0, φ, terms => by
    rw [substituteWithinCut, substituteWithinGo_visit]
    split <;> rename_i h <;> simp only [h, substituteWithinGo]
  | _ + 1, .atom _ _, _ | _ + 1, .tt, _ | _ + 1, .ff, _ => by
    simp only [substituteWithinCut, substituteWithin]
  | k + 1, .not φ, terms => by
    simp only [substituteWithinCut, substituteWithin, substituteWithinCut_eq n t cap k φ]
  | k + 1, .and φ ψ, terms | k + 1, .or φ ψ, terms | k + 1, .iff φ ψ, terms => by
    simp only [substituteWithinCut, substituteWithin, substituteWithinCut_eq n t cap k φ,
      substituteWithinCut_eq n t cap k ψ]

/-- `substituteWithin` at bounded native stack (`substituteWithin_eq_substituteWithinImpl`). -/
@[inline] def substituteWithinImpl (n : Nat) (t : Point) (cap : Nat) (φ : Formula) (terms : Nat) :
    Option (Formula × Nat) :=
  substituteWithinCut n t cap 64 φ terms

/-- Both replace each atom `.atom p c` by `(t.sign n p).cmp c`, using the quadratic coefficient
triple of `p`, and at an `.eps` point also whether `p` is the root's source polynomial. They add
the term count of each replacement to the running count and fail if it exceeds the cap at an
atom. `substituteWithinImpl` bounds the native stack used for the formula traversal. -/
@[csimp] theorem substituteWithin_eq_substituteWithinImpl :
    @substituteWithin = @substituteWithinImpl := by
  funext n t cap φ terms; exact (substituteWithinCut_eq n t cap 64 φ terms).symm

/-- The disjuncts `guard ∧ φ[t/x]` of the elimination at the points `pts`,
built in order, atom by atom. `nodes` counts the nodes of the disjuncts built
so far, after folding, and `terms` the terms of their guards and of every atom
substituted so far, before folding. The step declines as soon as either
exceeds its budget. -/
noncomputable def disjuncts (n : Nat) (φ : Formula) (budget : Budget) :
    List TestPoint → Nat → Nat → ElimResult (List Formula)
  | [], _, _ => .success []
  | t :: ts, nodes, terms =>
    match substituteWithin n t.point budget.maxTerms φ terms with
    | none => .declined .termBudget
    | some (s, subst) =>
    let d := mkAnd t.guard s
    let nodes := nodes + addedNodes d
    let terms := subst + Formula.termCount t.guard
    if budget.maxNodes < nodes then .declined .nodeBudget
    else if budget.maxTerms < terms then .declined .termBudget
    else match disjuncts n φ budget ts nodes terms with
      | .success ds => .success (d :: ds)
      | .declined r => .declined r

/-! # Compiled substitution with shared signs

`disjuncts` computes the sign of an atom's polynomial at a test point once per
occurrence. The compiled form (`disjunctsImpl`) tags each atom with a slot,
equal polynomials sharing a slot, and keeps two caches indexed by slot: the
coefficients in the eliminated coordinate, for the whole elimination, and the
sign at the current point, refilled for each point on demand. A cache entry
records its polynomial and is used only for an equal one, so the slots affect
speed alone. With `u` distinct polynomials among `a` occurrences at `p` points,
substitution makes at most `u` coefficient extractions and `p·u` sign
computations (test-point construction extracts coefficients separately); the
traversal and the term accounting still visit every occurrence up to the budget
cutoff. A finite root's products `u² + v²·d`, `u·w`, `w²`, `u·v` and `v·w` are
computed once, on first use by a nonconstant polynomial; the interval right of
the root, when it is the next point and the root is equal, reuses them and reads
the sign of `q(r)` from the signs at the root. The price is one hashing pass
over the atoms, a structural equality per cache hit and a `u`-cell sign array
per point, which an input with no repeated polynomial pays without sign reuse
within a point, and which a step declining at its first atom pays in full. -/

/-- `substituteWithin` on a slotted formula, reading and refilling the caches. -/
def substituteSlots (n : Nat) (t : Point) (sh : Shared) (cap : Nat) :
    Slotted → Nat → Array (Option (ListPoly × ListPoly.Quadratic)) → Array (Option (ListPoly × Sign)) →
      Option (Formula × Nat) × Array (Option (ListPoly × ListPoly.Quadratic)) ×
        Array (Option (ListPoly × Sign))
  | .atom p i c, terms, qs, ss =>
    let (s, qs, ss) := signAt n t sh p i qs ss
    let f := s.cmp c
    let terms := terms + Formula.termCount f
    (if cap < terms then none else some (f, terms), qs, ss)
  | .tt, terms, qs, ss => (some (.tt, terms), qs, ss)
  | .ff, terms, qs, ss => (some (.ff, terms), qs, ss)
  | .not φ, terms, qs, ss =>
    match substituteSlots n t sh cap φ terms qs ss with
    | (some (f, terms), qs, ss) => (some (mkNot f, terms), qs, ss)
    | (none, qs, ss) => (none, qs, ss)
  | .and φ ψ, terms, qs, ss =>
    match substituteSlots n t sh cap φ terms qs ss with
    | (some (f, terms), qs, ss) =>
      match substituteSlots n t sh cap ψ terms qs ss with
      | (some (g, terms), qs, ss) => (some (mkAnd f g, terms), qs, ss)
      | (none, qs, ss) => (none, qs, ss)
    | (none, qs, ss) => (none, qs, ss)
  | .or φ ψ, terms, qs, ss =>
    match substituteSlots n t sh cap φ terms qs ss with
    | (some (f, terms), qs, ss) =>
      match substituteSlots n t sh cap ψ terms qs ss with
      | (some (g, terms), qs, ss) => (some (mkOr f g, terms), qs, ss)
      | (none, qs, ss) => (none, qs, ss)
    | (none, qs, ss) => (none, qs, ss)
  | .iff φ ψ, terms, qs, ss =>
    match substituteSlots n t sh cap φ terms qs ss with
    | (some (f, terms), qs, ss) =>
      match substituteSlots n t sh cap ψ terms qs ss with
      | (some (g, terms), qs, ss) => (some (mkIff f g, terms), qs, ss)
      | (none, qs, ss) => (none, qs, ss)
    | (none, qs, ss) => (none, qs, ss)

/-- With shared data and caches right for `t`, `substituteSlots` on a slotted formula computes
`substituteWithin` on its erasure and leaves the caches right for `t`. -/
theorem substituteSlots_spec (n : Nat) (t : Point) (sh : Shared) (cap : Nat) (hc : SharedGood n t sh) :
    ∀ (φ : Slotted) (terms : Nat) (qs : Array (Option (ListPoly × ListPoly.Quadratic)))
      (ss : Array (Option (ListPoly × Sign))), CacheGood n t qs ss →
      (substituteSlots n t sh cap φ terms qs ss).1 = substituteWithin n t cap φ.erase terms ∧
        CacheGood n t (substituteSlots n t sh cap φ terms qs ss).2.1
          (substituteSlots n t sh cap φ terms qs ss).2.2
  | .atom p i c, terms, qs, ss, h => by
    obtain ⟨e, g⟩ := signAt_spec n t sh p i qs ss hc h
    simp only [substituteSlots, Slotted.erase, substituteWithin, e]
    exact ⟨by first | trivial | rfl, g⟩
  | .tt, _, _, _, h => ⟨by simp [substituteSlots, Slotted.erase, substituteWithin], h⟩
  | .ff, _, _, _, h => ⟨by simp [substituteSlots, Slotted.erase, substituteWithin], h⟩
  | .not φ, terms, qs, ss, h => by
    obtain ⟨e, g⟩ := substituteSlots_spec n t sh cap hc φ terms qs ss h
    simp only [substituteSlots, Slotted.erase, substituteWithin]
    rcases hr : substituteSlots n t sh cap φ terms qs ss with ⟨_ | ⟨f, k⟩, qs', ss'⟩
    · rw [hr] at e g; simp only at e g; simp only [← e]; exact ⟨by first | trivial | rfl, g⟩
    · rw [hr] at e g; simp only at e g; simp only [← e]; exact ⟨by first | trivial | rfl, g⟩
  | .and φ ψ, terms, qs, ss, h => by
    obtain ⟨e, g⟩ := substituteSlots_spec n t sh cap hc φ terms qs ss h
    simp only [substituteSlots, Slotted.erase, substituteWithin]
    rcases hr : substituteSlots n t sh cap φ terms qs ss with ⟨_ | ⟨f, k⟩, qs', ss'⟩
    · rw [hr] at e g; simp only at e g; simp only [← e]; exact ⟨by first | trivial | rfl, g⟩
    · rw [hr] at e g; simp only at e g ⊢
      obtain ⟨e', g'⟩ := substituteSlots_spec n t sh cap hc ψ k qs' ss' g
      rcases hr' : substituteSlots n t sh cap ψ k qs' ss' with ⟨_ | ⟨f', k'⟩, qs'', ss''⟩
      · rw [hr'] at e' g'; simp only at e' g'; simp only [← e, ← e']; exact ⟨by first | trivial | rfl, g'⟩
      · rw [hr'] at e' g'; simp only at e' g'; simp only [← e, ← e']; exact ⟨by first | trivial | rfl, g'⟩
  | .or φ ψ, terms, qs, ss, h | .iff φ ψ, terms, qs, ss, h => by
    obtain ⟨e, g⟩ := substituteSlots_spec n t sh cap hc φ terms qs ss h
    simp only [substituteSlots, Slotted.erase, substituteWithin]
    rcases hr : substituteSlots n t sh cap φ terms qs ss with ⟨_ | ⟨f, k⟩, qs', ss'⟩
    · rw [hr] at e g; simp only at e g; simp only [← e]; exact ⟨by first | trivial | rfl, g⟩
    · rw [hr] at e g; simp only at e g ⊢
      obtain ⟨e', g'⟩ := substituteSlots_spec n t sh cap hc ψ k qs' ss' g
      rcases hr' : substituteSlots n t sh cap ψ k qs' ss' with ⟨_ | ⟨f', k'⟩, qs'', ss''⟩
      · rw [hr'] at e' g'; simp only at e' g'; simp only [← e, ← e']; exact ⟨by first | trivial | rfl, g'⟩
      · rw [hr'] at e' g'; simp only at e' g'; simp only [← e, ← e']; exact ⟨by first | trivial | rfl, g'⟩

/-- `substituteSlots` over the pending work `todo` onto the results `rs`, threading the term
count and the caches, at constant native stack (`substituteSlotsGo_visit`). -/
def substituteSlotsGo (n : Nat) (t : Point) (sh : Shared) (cap : Nat) :
    List Slotted.Task → List Formula → Nat → Array (Option (ListPoly × ListPoly.Quadratic)) →
      Array (Option (ListPoly × Sign)) →
        Option (Formula × Nat) × Array (Option (ListPoly × ListPoly.Quadratic)) ×
          Array (Option (ListPoly × Sign))
  | [], [], terms, qs, ss => (some (.tt, terms), qs, ss)
  | [], r :: _, terms, qs, ss => (some (r, terms), qs, ss)
  | .visit (.atom p i c) :: todo, rs, terms, qs, ss =>
    let (s, qs, ss) := signAt n t sh p i qs ss
    let f := s.cmp c
    let terms := terms + Formula.termCount f
    if cap < terms then (none, qs, ss) else substituteSlotsGo n t sh cap todo (f :: rs) terms qs ss
  | .visit .tt :: todo, rs, terms, qs, ss =>
    substituteSlotsGo n t sh cap todo (.tt :: rs) terms qs ss
  | .visit .ff :: todo, rs, terms, qs, ss =>
    substituteSlotsGo n t sh cap todo (.ff :: rs) terms qs ss
  | .visit (.not φ) :: todo, rs, terms, qs, ss =>
    substituteSlotsGo n t sh cap (.visit φ :: .not :: todo) rs terms qs ss
  | .visit (.and φ ψ) :: todo, rs, terms, qs, ss =>
    substituteSlotsGo n t sh cap (.visit φ :: .visit ψ :: .and :: todo) rs terms qs ss
  | .visit (.or φ ψ) :: todo, rs, terms, qs, ss =>
    substituteSlotsGo n t sh cap (.visit φ :: .visit ψ :: .or :: todo) rs terms qs ss
  | .visit (.iff φ ψ) :: todo, rs, terms, qs, ss =>
    substituteSlotsGo n t sh cap (.visit φ :: .visit ψ :: .iff :: todo) rs terms qs ss
  | .not :: todo, [], terms, qs, ss => substituteSlotsGo n t sh cap todo [] terms qs ss
  | .not :: todo, r :: rs, terms, qs, ss =>
    substituteSlotsGo n t sh cap todo (mkNot r :: rs) terms qs ss
  | .and :: todo, [], terms, qs, ss | .and :: todo, [_], terms, qs, ss
  | .or :: todo, [], terms, qs, ss | .or :: todo, [_], terms, qs, ss
  | .iff :: todo, [], terms, qs, ss | .iff :: todo, [_], terms, qs, ss =>
    substituteSlotsGo n t sh cap todo [] terms qs ss
  | .and :: todo, r :: s :: rs, terms, qs, ss =>
    substituteSlotsGo n t sh cap todo (mkAnd s r :: rs) terms qs ss
  | .or :: todo, r :: s :: rs, terms, qs, ss =>
    substituteSlotsGo n t sh cap todo (mkOr s r :: rs) terms qs ss
  | .iff :: todo, r :: s :: rs, terms, qs, ss =>
    substituteSlotsGo n t sh cap todo (mkIff s r :: rs) terms qs ss
termination_by todo => (todo.map Slotted.Task.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals try simp [Slotted.Task.cost]
  all_goals omega

/-- A pending visit runs the substitution on `φ` with the incoming term count, pushes its formula
and continues with the returned count and caches on success, and returns failure with the returned
caches otherwise. -/
theorem substituteSlotsGo_visit (n : Nat) (t : Point) (sh : Shared) (cap : Nat) :
    ∀ (φ : Slotted) (todo : List Slotted.Task) (rs : List Formula) (terms : Nat)
      (qs : Array (Option (ListPoly × ListPoly.Quadratic)))
      (ss : Array (Option (ListPoly × Sign))),
      substituteSlotsGo n t sh cap (.visit φ :: todo) rs terms qs ss =
        match substituteSlots n t sh cap φ terms qs ss with
        | (some (f, terms), qs, ss) => substituteSlotsGo n t sh cap todo (f :: rs) terms qs ss
        | (none, qs, ss) => (none, qs, ss)
  | .atom p i c, todo, rs, terms, qs, ss => by
    rw [substituteSlotsGo]; simp only [substituteSlots]; split <;> rfl
  | .tt, _, _, _, _, _ | .ff, _, _, _, _, _ => by rw [substituteSlotsGo]; rfl
  | .not φ, todo, rs, terms, qs, ss => by
    rw [substituteSlotsGo, substituteSlotsGo_visit n t sh cap φ]; simp only [substituteSlots]
    split <;> first | rfl | rw [substituteSlotsGo]
  | .and φ ψ, todo, rs, terms, qs, ss | .or φ ψ, todo, rs, terms, qs, ss
  | .iff φ ψ, todo, rs, terms, qs, ss => by
    rw [substituteSlotsGo, substituteSlotsGo_visit n t sh cap φ]; simp only [substituteSlots]
    split
    · rw [substituteSlotsGo_visit n t sh cap ψ]
      split <;> first | rfl | rw [substituteSlotsGo]
    · rfl

/-- `substituteSlots`, recursing natively to depth `k` and handing the subformulas below it to
`substituteSlotsGo` (`substituteSlotsCut_eq`). -/
def substituteSlotsCut (n : Nat) (t : Point) (sh : Shared) (cap : Nat) :
    Nat → @& Slotted → Nat → Array (Option (ListPoly × ListPoly.Quadratic)) →
      Array (Option (ListPoly × Sign)) →
        Option (Formula × Nat) × Array (Option (ListPoly × ListPoly.Quadratic)) ×
          Array (Option (ListPoly × Sign))
  | 0, φ, terms, qs, ss => substituteSlotsGo n t sh cap [.visit φ] [] terms qs ss
  | _ + 1, .atom p i c, terms, qs, ss =>
    let (s, qs, ss) := signAt n t sh p i qs ss
    let f := s.cmp c
    let terms := terms + Formula.termCount f
    (if cap < terms then none else some (f, terms), qs, ss)
  | _ + 1, .tt, terms, qs, ss => (some (.tt, terms), qs, ss)
  | _ + 1, .ff, terms, qs, ss => (some (.ff, terms), qs, ss)
  | k + 1, .not φ, terms, qs, ss =>
    match substituteSlotsCut n t sh cap k φ terms qs ss with
    | (some (f, terms), qs, ss) => (some (mkNot f, terms), qs, ss)
    | (none, qs, ss) => (none, qs, ss)
  | k + 1, .and φ ψ, terms, qs, ss =>
    match substituteSlotsCut n t sh cap k φ terms qs ss with
    | (some (f, terms), qs, ss) =>
      match substituteSlotsCut n t sh cap k ψ terms qs ss with
      | (some (g, terms), qs, ss) => (some (mkAnd f g, terms), qs, ss)
      | (none, qs, ss) => (none, qs, ss)
    | (none, qs, ss) => (none, qs, ss)
  | k + 1, .or φ ψ, terms, qs, ss =>
    match substituteSlotsCut n t sh cap k φ terms qs ss with
    | (some (f, terms), qs, ss) =>
      match substituteSlotsCut n t sh cap k ψ terms qs ss with
      | (some (g, terms), qs, ss) => (some (mkOr f g, terms), qs, ss)
      | (none, qs, ss) => (none, qs, ss)
    | (none, qs, ss) => (none, qs, ss)
  | k + 1, .iff φ ψ, terms, qs, ss =>
    match substituteSlotsCut n t sh cap k φ terms qs ss with
    | (some (f, terms), qs, ss) =>
      match substituteSlotsCut n t sh cap k ψ terms qs ss with
      | (some (g, terms), qs, ss) => (some (mkIff f g, terms), qs, ss)
      | (none, qs, ss) => (none, qs, ss)
    | (none, qs, ss) => (none, qs, ss)

/-- For every cutoff, both traversals add the term count of each atom's substituted comparison
formula before folding the connectives and fail if the updated count exceeds the cap at an
atom. Both use the supplied shared data and caches and return identical caches on success or
failure. -/
theorem substituteSlotsCut_eq (n : Nat) (t : Point) (sh : Shared) (cap : Nat) :
    ∀ (k : Nat) (φ : Slotted) (terms : Nat) (qs : Array (Option (ListPoly × ListPoly.Quadratic)))
      (ss : Array (Option (ListPoly × Sign))),
      substituteSlotsCut n t sh cap k φ terms qs ss = substituteSlots n t sh cap φ terms qs ss
  | 0, φ, terms, qs, ss => by
    rw [substituteSlotsCut, substituteSlotsGo_visit]
    split <;> rename_i h <;> simp only [h, substituteSlotsGo]
  | _ + 1, .atom _ _ _, _, _, _ | _ + 1, .tt, _, _, _ | _ + 1, .ff, _, _, _ => by
    simp only [substituteSlotsCut, substituteSlots]
  | k + 1, .not φ, terms, qs, ss => by
    simp only [substituteSlotsCut, substituteSlots, substituteSlotsCut_eq n t sh cap k φ]
  | k + 1, .and φ ψ, terms, qs, ss | k + 1, .or φ ψ, terms, qs, ss
  | k + 1, .iff φ ψ, terms, qs, ss => by
    simp only [substituteSlotsCut, substituteSlots, substituteSlotsCut_eq n t sh cap k φ,
      substituteSlotsCut_eq n t sh cap k ψ]

/-- `substituteSlots` at bounded native stack (`substituteSlots_eq_substituteSlotsImpl`). -/
@[inline] def substituteSlotsImpl (n : Nat) (t : Point) (sh : Shared) (cap : Nat) (φ : Slotted)
    (terms : Nat) (qs : Array (Option (ListPoly × ListPoly.Quadratic)))
    (ss : Array (Option (ListPoly × Sign))) :
    Option (Formula × Nat) × Array (Option (ListPoly × ListPoly.Quadratic)) ×
      Array (Option (ListPoly × Sign)) :=
  substituteSlotsCut n t sh cap 64 φ terms qs ss

/-- Both build the same formula from the supplied shared data and caches, add each atom
replacement's term count to the running total, and fail if that total exceeds the cap at an atom.
Both return the same caches on success or failure. `substituteSlotsImpl` bounds the native stack
used for formula traversal. -/
@[csimp] theorem substituteSlots_eq_substituteSlotsImpl :
    @substituteSlots = @substituteSlotsImpl := by
  funext n t sh cap φ terms qs ss; exact (substituteSlotsCut_eq n t sh cap 64 φ terms qs ss).symm

/-- `disjuncts` over a slotted matrix with `u` slots, the coefficient cache `qs`
and the data `last` passed on by the previous point. -/
def disjunctsFrom (n : Nat) (φ : Slotted) (u : Nat) (budget : Budget) :
    Array (Option (ListPoly × ListPoly.Quadratic)) → Option (Root × Shared) → List TestPoint →
      Nat → Nat → ElimResult (List Formula)
  | _, _, [], _, _ => .success []
  | qs, last, t :: ts, nodes, terms =>
    let sh := Shared.start last t.point
    match substituteSlots n t.point sh budget.maxTerms φ terms qs (Array.replicate u none) with
    | (none, _, _) => .declined .termBudget
    | (some (s, subst), qs, ss) =>
    let d := mkAnd t.guard s
    let nodes := nodes + addedNodes d
    let terms := subst + Formula.termCount t.guard
    if budget.maxNodes < nodes then .declined .nodeBudget
    else if budget.maxTerms < terms then .declined .termBudget
    else match disjunctsFrom n φ u budget qs (Shared.next t.point sh ss) ts nodes terms with
      | .success ds => .success (d :: ds)
      | .declined r => .declined r

/-- Suppose each occupied coefficient slot holds `ListPoly.quadratic n` of its polynomial and any
saved root data is valid for the interval immediately to that root's right. Under those cache
hypotheses, both build the same ordered list of guards conjoined with their substitutions into the
erased matrix, or return the same node or term budget decline. -/
theorem disjunctsFrom_eq (n : Nat) (φ : Slotted) (u : Nat) (budget : Budget) :
    ∀ (pts : List TestPoint) (qs : Array (Option (ListPoly × ListPoly.Quadratic)))
      (last : Option (Root × Shared)) (nodes terms : Nat),
      (∀ (i : Nat) p q, qs[i]? = some (some (p, q)) → q = ListPoly.quadratic n p) →
      LastGood n last →
      disjunctsFrom n φ u budget qs last pts nodes terms = disjuncts n φ.erase budget pts nodes terms
  | [], _, _, _, _, _, _ => rfl
  | t :: ts, qs, last, nodes, terms, hq, hl => by
    have h0 : CacheGood n t.point qs (Array.replicate u none) := by
      refine ⟨hq, fun i p s h => ?_⟩
      simp [Array.getElem?_replicate] at h
    have hs := Shared.start_good n last t.point hl
    obtain ⟨e, g⟩ := substituteSlots_spec n t.point _ budget.maxTerms hs φ terms qs _ h0
    simp only [disjunctsFrom, disjuncts]
    rcases hr : substituteSlots n t.point (Shared.start last t.point) budget.maxTerms φ terms qs
      (Array.replicate u none) with ⟨_ | ⟨s, subst⟩, qs', ss'⟩
    · rw [hr] at e g; simp only at e g; simp only [← e]
    · rw [hr] at e g; simp only at e g
      simp only [← e, disjunctsFrom_eq n φ u budget ts qs' _ _ _ g.1
        (Shared.next_good n t.point _ qs' ss' hs g)]

/-- `disjuncts`, compiled as written, for a matrix with at most one atom
(`disjunctsPlain_eq`). -/
def disjunctsPlain (n : Nat) (φ : Formula) (budget : Budget) :
    List TestPoint → Nat → Nat → ElimResult (List Formula)
  | [], _, _ => .success []
  | t :: ts, nodes, terms =>
    match substituteWithin n t.point budget.maxTerms φ terms with
    | none => .declined .termBudget
    | some (s, subst) =>
    let d := mkAnd t.guard s
    let nodes := nodes + addedNodes d
    let terms := subst + Formula.termCount t.guard
    if budget.maxNodes < nodes then .declined .nodeBudget
    else if budget.maxTerms < terms then .declined .termBudget
    else match disjunctsPlain n φ budget ts nodes terms with
      | .success ds => .success (d :: ds)
      | .declined r => .declined r

/-- Both build the same guarded substitutions in test-point order, or decline with the same
reason when a substitution or the cumulative node or term budget check fails. An empty test-point
list succeeds with an empty result. -/
theorem disjunctsPlain_eq (n : Nat) (φ : Formula) (budget : Budget) :
    ∀ (pts : List TestPoint) (nodes terms : Nat),
      disjunctsPlain n φ budget pts nodes terms = disjuncts n φ budget pts nodes terms
  | [], _, _ => rfl
  | t :: ts, nodes, terms => by
    simp only [disjunctsPlain, disjuncts, disjunctsPlain_eq n φ budget ts]

/-- The disjuncts of `r` after the reversed list `acc`, which the compiled twins of
`disjunctsFrom` and `disjunctsPlain` build in reverse so that they run at constant native stack. -/
def after (acc : List Formula) : ElimResult (List Formula) → ElimResult (List Formula)
  | .success ds => .success (acc.reverse ++ ds)
  | .declined r => .declined r

/-- `after []` is the identity. -/
theorem after_nil (r : ElimResult (List Formula)) : after [] r = r := by
  cases r <;> rfl

/-- `after (d :: acc)` prepends `acc.reverse ++ [d]` to a successful list of disjuncts and
preserves a decline reason. -/
theorem after_cons (acc : List Formula) (d : Formula) (r : ElimResult (List Formula)) :
    after (d :: acc) r =
      after acc (match r with | .success ds => .success (d :: ds) | .declined r => .declined r) := by
  cases r <;> simp [after]

/-- `disjuncts` over a slotted matrix with `u` slots, the coefficient cache `qs`
and the data `last` passed on by the previous point, after the reversed disjuncts `acc`
(`disjunctsFromOnto_eq`). The compiled code of `disjunctsFrom`. -/
def disjunctsFromOnto (n : Nat) (φ : Slotted) (u : Nat) (budget : Budget) :
    Array (Option (ListPoly × ListPoly.Quadratic)) → Option (Root × Shared) → List TestPoint →
      Nat → Nat → List Formula → ElimResult (List Formula)
  | _, _, [], _, _, acc => .success acc.reverse
  | qs, last, t :: ts, nodes, terms, acc =>
    let sh := Shared.start last t.point
    match substituteSlots n t.point sh budget.maxTerms φ terms qs (Array.replicate u none) with
    | (none, _, _) => .declined .termBudget
    | (some (s, subst), qs, ss) =>
    let d := mkAnd t.guard s
    let nodes := nodes + addedNodes d
    let terms := subst + Formula.termCount t.guard
    if budget.maxNodes < nodes then .declined .nodeBudget
    else if budget.maxTerms < terms then .declined .termBudget
    else disjunctsFromOnto n φ u budget qs (Shared.next t.point sh ss) ts nodes terms (d :: acc)

/-- On success, `disjunctsFromOnto` prepends `acc.reverse` to the disjuncts that
`disjunctsFrom` builds from the same arguments; on decline, it returns the same reason. -/
theorem disjunctsFromOnto_eq (n : Nat) (φ : Slotted) (u : Nat) (budget : Budget) :
    ∀ (pts : List TestPoint) (qs : Array (Option (ListPoly × ListPoly.Quadratic)))
      (last : Option (Root × Shared)) (nodes terms : Nat) (acc : List Formula),
      disjunctsFromOnto n φ u budget qs last pts nodes terms acc =
        after acc (disjunctsFrom n φ u budget qs last pts nodes terms)
  | [], _, _, _, _, _ => by simp [disjunctsFromOnto, disjunctsFrom, after]
  | t :: ts, qs, last, nodes, terms, acc => by
    simp only [disjunctsFromOnto, disjunctsFrom]
    rcases substituteSlots n t.point (Shared.start last t.point) budget.maxTerms φ terms qs
      (Array.replicate u none) with ⟨_ | ⟨s, subst⟩, qs', ss'⟩
    · rfl
    · simp only
      split
      · rfl
      · split
        · rfl
        · rw [disjunctsFromOnto_eq n φ u budget ts, after_cons]

/-- `disjunctsFrom` at constant native stack (`disjunctsFrom_eq_disjunctsFromImpl`). -/
def disjunctsFromImpl (n : Nat) (φ : Slotted) (u : Nat) (budget : Budget)
    (qs : Array (Option (ListPoly × ListPoly.Quadratic))) (last : Option (Root × Shared))
    (pts : List TestPoint) (nodes terms : Nat) : ElimResult (List Formula) :=
  disjunctsFromOnto n φ u budget qs last pts nodes terms []

/-- `disjunctsFromImpl` returns the same guarded disjuncts or budget decline as `disjunctsFrom`.
The implementation traverses the test-point list at constant native stack. -/
@[csimp] theorem disjunctsFrom_eq_disjunctsFromImpl : @disjunctsFrom = @disjunctsFromImpl := by
  funext n φ u budget qs last pts nodes terms
  rw [disjunctsFromImpl, disjunctsFromOnto_eq, after_nil]

/-- `disjuncts` for a matrix with at most one atom, after the reversed disjuncts `acc`
(`disjunctsPlainOnto_eq`). The compiled code of `disjunctsPlain`. -/
def disjunctsPlainOnto (n : Nat) (φ : Formula) (budget : Budget) :
    List TestPoint → Nat → Nat → List Formula → ElimResult (List Formula)
  | [], _, _, acc => .success acc.reverse
  | t :: ts, nodes, terms, acc =>
    match substituteWithin n t.point budget.maxTerms φ terms with
    | none => .declined .termBudget
    | some (s, subst) =>
    let d := mkAnd t.guard s
    let nodes := nodes + addedNodes d
    let terms := subst + Formula.termCount t.guard
    if budget.maxNodes < nodes then .declined .nodeBudget
    else if budget.maxTerms < terms then .declined .termBudget
    else disjunctsPlainOnto n φ budget ts nodes terms (d :: acc)

/-- On success, `disjunctsPlainOnto` prepends `acc.reverse` to the disjuncts that
`disjunctsPlain` builds from the same arguments; on decline, it returns the same reason. -/
theorem disjunctsPlainOnto_eq (n : Nat) (φ : Formula) (budget : Budget) :
    ∀ (pts : List TestPoint) (nodes terms : Nat) (acc : List Formula),
      disjunctsPlainOnto n φ budget pts nodes terms acc = after acc
        (disjunctsPlain n φ budget pts nodes terms)
  | [], _, _, _ => by simp [disjunctsPlainOnto, disjunctsPlain, after]
  | t :: ts, nodes, terms, acc => by
    simp only [disjunctsPlainOnto, disjunctsPlain]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [disjunctsPlainOnto_eq n φ budget ts, after_cons]

/-- `disjunctsPlain` at constant native stack (`disjunctsPlain_eq_disjunctsPlainImpl`). -/
def disjunctsPlainImpl (n : Nat) (φ : Formula) (budget : Budget) (pts : List TestPoint)
    (nodes terms : Nat) : ElimResult (List Formula) :=
  disjunctsPlainOnto n φ budget pts nodes terms []

/-- `disjunctsPlainImpl` returns the same guarded disjuncts or budget decline as `disjunctsPlain`.
The implementation traverses the test-point list at constant native stack. -/
@[csimp] theorem disjunctsPlain_eq_disjunctsPlainImpl : @disjunctsPlain = @disjunctsPlainImpl := by
  funext n φ budget pts nodes terms
  rw [disjunctsPlainImpl, disjunctsPlainOnto_eq, after_nil]

/-- `disjuncts`, sharing coefficients and signs between equal atom polynomials
(`disjuncts_eq_disjunctsImpl`). A matrix with at most one atom has no sign to
share within a point, so it runs `disjunctsPlain`, trading the reuse of that
atom's coefficients across points for skipping the cache setup. -/
def disjunctsImpl (n : Nat) (φ : Formula) (budget : Budget) (pts : List TestPoint)
    (nodes terms : Nat) : ElimResult (List Formula) :=
  match pts with
  | [] => .success []
  | _ =>
    if atomsUpTo2 φ 0 < 2 then disjunctsPlain n φ budget pts nodes terms else
    let r := slotted φ {}
    disjunctsFrom n r.1 r.2.size budget (Array.replicate r.2.size none) none pts nodes terms

/-- Both functions return the same ordered list of guarded substitutions or the same budget
decline. With a nonempty point list and at least two atoms, `disjunctsImpl` caches coefficients
across points and signs for repeated polynomials within a point. -/
@[csimp] theorem disjuncts_eq_disjunctsImpl : @disjuncts = @disjunctsImpl := by
  funext n φ budget pts nodes terms
  unfold disjunctsImpl
  split
  · rfl
  · split
    · exact (disjunctsPlain_eq n φ budget pts nodes terms).symm
    · dsimp only
      rw [disjunctsFrom_eq, erase_slotted]
      · intro i p q h
        simp [Array.getElem?_replicate] at h
      · intro _ _ h; cases h


/-- The decline for coordinate `n` of degree `d` above two: `pivotBudget` when
Gauss pivots were tried (`tried`) and `φ` has one, so a budget refused them, and
`degreeExceeded` otherwise. Only a degree decline evaluates it. -/
def degreeReason (n d : Nat) (tried : Bool) (φ : Formula) : Reason :=
  if tried && Gauss.hasPivot n φ then .pivotBudget n d else .degreeExceeded n d 2

/-- Validate and normalize; then substitute the root of the first Gauss pivot
within the work budget `maxTerms` whose result fits the node and term budgets,
at any degree, or else check degrees and the step budget and substitute the
points of `elimSet`, declining once the disjuncts built exceed the budget. With
`neg`, the caller negates the result, and the pivot's result must fit after
that negation. The size of the whole output is not yet checked. -/
def elimCore (n : Nat) (φ : Formula) (budget : Budget) (neg : Bool := false) :
    ElimResult Formula :=
  if ¬ φ.Valid (n + 1) then .declined .malformed else
  let φ := Formula.normalizeAtoms φ
  let fits ψ :=
    let χ := if neg then mkNot ψ else ψ
    decide (Formula.nodeCount χ ≤ budget.maxNodes) &&
      decide (Formula.termCount χ ≤ budget.maxTerms)
  match (if 0 < budget.maxSteps then Gauss.eliminate? n budget.maxTerms fits φ else none) with
  | some ψ => .success ψ
  | none =>
  match Formula.offending? n 2 φ with
  | some (_, d) => .declined (degreeReason n d (0 < budget.maxSteps) φ)
  | none =>
    let pts := elimSet n φ
    if budget.maxSteps < pts.length then .declined .stepBudget
    else match disjuncts n φ budget pts 0 0 with
      | .success ds => .success (mkOrList ds)
      | .declined r => .declined r

/-- Accept a produced formula within the node and term budgets. -/
def checkSize (budget : Budget) (ψ : Formula) : ElimResult Formula :=
  if budget.maxNodes < Formula.nodeCount ψ then .declined .nodeBudget
  else if budget.maxTerms < Formula.termCount ψ then .declined .termBudget
  else .success ψ

/-- Eliminate `∃ x` from a list-form formula of arity `n + 1`, `x` being the
last coordinate. Unless a Gauss pivot applies, every atom must have degree at
most two in `x`. The output is simplified before its final size check; the
pivot's fit test and the per-disjunct budgets apply to the unsimplified
output. -/
def elim (n : Nat) (φ : Formula) (budget : Budget := {}) : ElimResult Formula :=
  match elimCore n φ budget with
  | .success ψ => checkSize budget (Formula.simplify ψ)
  | .declined r => .declined r

/-- Eliminate `∀ x` as `¬ ∃ x, ¬ φ`. -/
def elimForall (n : Nat) (φ : Formula) (budget : Budget := {}) : ElimResult Formula :=
  match elimCore n (.not φ) budget true with
  | .success ψ => checkSize budget (Formula.simplify (mkNot ψ))
  | .declined r => .declined r

/-- Eliminate one quantifier of the given kind. -/
def elimQuant (q : Quantifier) (n : Nat) (φ : Formula) (budget : Budget := {}) :
    ElimResult Formula :=
  match q with
  | .existsReal => elim n φ budget
  | .forallReal => elimForall n φ budget

/-- Eliminate the innermost `sel.length` quantifiers `q`, of the coordinates
`m - 1, m - 2, …`, by `Gauss.batch` on the normalized matrix (its negation for
`∀`), dropping the eliminated coordinates and simplifying once. -/
def elimBatch (q : Quantifier) (m : Nat) (sel : List Nat) (φ : Formula) : Option Formula :=
  let φ := Formula.normalizeAtoms φ
  let k := m - sel.length
  match q with
  | .existsReal => (Gauss.batch m sel φ).map fun ψ => Formula.simplify (Gauss.truncate k ψ)
  | .forallReal =>
    (Gauss.batch m sel (.not φ)).map fun ψ => Formula.simplify (mkNot (Gauss.truncate k ψ))

/-- Outcome of quantifier elimination on a prefix. A residual retains the
remaining prefix, outermost first, over the current matrix, which may be the original input. -/
inductive Outcome where
  /-- Every quantifier was eliminated, with the quantifier-free result `ψ`. -/
  | success (ψ : Formula)
  /-- Elimination stopped for `reason`, leaving the quantifiers `«prefix»`, outermost first, over
  the current `matrix`, which may be the original input. -/
  | residual («prefix» : List Quantifier) (matrix : Formula) (reason : Reason)
  deriving DecidableEq, Repr

/-- Eliminate `q` of coordinate `m` after moving to it the first candidate `j`
of `cands` for which that succeeds, returning `j`. A decline carries the
first candidate's reason, naming its source binder `name j`; with no
candidate, `sizeEstimate`. Compiled code runs the loop `elimFirstFrom`
(`elimFirst_eq_elimFirstImpl`). -/
noncomputable def elimFirst (q : Quantifier) (m : Nat) (φ : Formula) (budget : Budget) (name : Nat → Nat) :
    List Nat → ElimResult (Nat × Formula)
  | [] => .declined .sizeEstimate
  | j :: js =>
    match elimQuant q m (Formula.swapTo j m φ) budget with
    | .success ψ => .success (j, ψ)
    | .declined r =>
      match elimFirst q m φ budget name js with
      | .success x => .success x
      | .declined _ => .declined (r.rename (name j))

/-- `elimFirst` as a loop: `first` holds the first declined candidate and its reason,
renamed once if every candidate declines. -/
def elimFirstFrom (q : Quantifier) (m : Nat) (φ : Formula) (budget : Budget)
    (name : Nat → Nat) : Option (Nat × Reason) → List Nat → ElimResult (Nat × Formula)
  | first, [] =>
    .declined (match first with
      | some (j, r) => r.rename (name j)
      | none => .sizeEstimate)
  | first, j :: js =>
    match elimQuant q m (Formula.swapTo j m φ) budget with
    | .success ψ => .success (j, ψ)
    | .declined r => elimFirstFrom q m φ budget name (first.or (some (j, r))) js

/-- `elimFirstFrom` with no declined candidate yet is `elimFirst`; with a first declined
candidate `j` and reason `r`, it is `elimFirst`, whose decline is replaced by `r` renamed for
`j`. -/
theorem elimFirstFrom_eq (q : Quantifier) (m : Nat) (φ : Formula) (budget : Budget)
    (name : Nat → Nat) : ∀ (js : List Nat) (first : Option (Nat × Reason)),
    elimFirstFrom q m φ budget name first js =
      match first with
      | none => elimFirst q m φ budget name js
      | some (j, r) =>
        match elimFirst q m φ budget name js with
        | .success x => .success x
        | .declined _ => .declined (r.rename (name j))
  | [], none => rfl
  | [], some (_, _) => rfl
  | j :: js, first => by
    simp only [elimFirstFrom, elimFirst]
    cases elimQuant q m (Formula.swapTo j m φ) budget with
    | success ψ => cases first <;> rfl
    | declined r =>
      simp only
      rw [elimFirstFrom_eq q m φ budget name js]
      cases first with
      | none => rfl
      | some x => cases elimFirst q m φ budget name js <;> rfl

/-- `elimFirst` with one renaming. -/
def elimFirstImpl (q : Quantifier) (m : Nat) (φ : Formula) (budget : Budget)
    (name : Nat → Nat) (js : List Nat) : ElimResult (Nat × Formula) :=
  elimFirstFrom q m φ budget name none js

/-- `elimFirstImpl` returns the same first candidate whose elimination succeeds, with its result,
as `elimFirst`, and otherwise the same decline: the first candidate's reason renamed for its
source binder, or `sizeEstimate` when there is no candidate. -/
@[csimp] theorem elimFirst_eq_elimFirstImpl : @elimFirst = @elimFirstImpl := by
  funext q m φ budget name js
  exact (elimFirstFrom_eq q m φ budget name js none).symm

/-- An upper bound on the size of the elimination set of coordinate `n` of a
matrix with restricting equations `eqs` (`Gauss.equations`) and distinct atom
polynomials `ps`, computing no discriminant with nonconstant coefficients. A restricted set counts two quadratic roots if its
equation is quadratic, and one linear root if it is linear unless its
quadratic coefficient is a nonzero constant. Otherwise a distinct atom polynomial with constant coefficients counts its
own points exactly. Any other counts four quadratic points if it is
quadratic, and two linear points if it is linear unless its quadratic
coefficient is a nonzero constant, whose guard is false. -/
def pointBoundOf (n : Nat) (eqs ps : List ListPoly) : Nat :=
  match eqs.find? (nonvanishing n) with
  | some p =>
    let q := ListPoly.quadratic n p
    (if q.a.isEmpty then 0 else 2) +
      (if q.b.isEmpty || (ListPoly.constVal? q.a).isSome && !q.a.isEmpty then 0 else 1)
  | none =>
  1 + (ps.map fun p =>
    let q := ListPoly.quadratic n p
    if (ListPoly.constVal? q.a).isSome && (ListPoly.constVal? q.b).isSome &&
        (ListPoly.constVal? q.c).isSome then
      ((boundaries n p).filter fun t => !isFalse t.guard).length
    else (if q.a.isEmpty then 0 else 4) +
      (if q.b.isEmpty || (ListPoly.constVal? q.a).isSome && !q.a.isEmpty then 0 else 2)).sum

/-- `pointBoundOf` for the matrix `φ`, or `¬ φ` when `neg` holds. -/
def pointBound (neg : Bool) (n : Nat) (φ : Formula) : Nat :=
  pointBoundOf n (Gauss.equations neg φ) (dedup (Formula.polys φ))

/-- The maximum exponent of coordinate `j` over the polynomials `ps`. -/
def degreeAt (j : Nat) (ps : List ListPoly) : Nat :=
  ps.foldr (fun p d => max (ListPoly.lastDegree j p) d) 0

/-- The coordinatewise maximum of two exponent vectors, the shorter padded with zeros. -/
def maxExps : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => max x y :: maxExps a b

/-- `maxExps` with the merged prefix kept reversed in `acc`, in tail position
(`maxExpsGo_eq`). -/
def maxExpsGo : List Nat → List Nat → List Nat → List Nat
  | [], b, acc => acc.reverseAux b
  | a, [], acc => acc.reverseAux a
  | x :: a, y :: b, acc => maxExpsGo a b (max x y :: acc)

/-- `maxExpsGo a b acc` is the reverse of `acc` followed by `maxExps a b`. -/
theorem maxExpsGo_eq : ∀ (a b acc : List Nat), maxExpsGo a b acc = acc.reverse ++ maxExps a b
  | [], b, acc => by simp [maxExpsGo, maxExps, List.reverseAux_eq]
  | _ :: _, [], acc => by simp [maxExpsGo, maxExps, List.reverseAux_eq]
  | x :: a, y :: b, acc => by simp [maxExpsGo, maxExps, maxExpsGo_eq a b]

/-- `maxExps` at constant native stack (`maxExps_eq_maxExpsImpl`). -/
@[inline] def maxExpsImpl (a b : List Nat) : List Nat := maxExpsGo a b []

/-- `maxExpsImpl` computes the same coordinatewise maximum of two exponent vectors as `maxExps`,
the missing entries of the shorter one taken as zero, at constant native stack. -/
@[csimp] theorem maxExps_eq_maxExpsImpl : @maxExps = @maxExpsImpl := by
  funext a b; simp [maxExpsImpl, maxExpsGo_eq]

/-- Entry `j` of `maxExps a b`, with zero default, is the larger of the entries `j` of `a` and
`b`. -/
theorem getD_maxExps : ∀ (a b : List Nat) (j : Nat),
    (maxExps a b).getD j 0 = max (a.getD j 0) (b.getD j 0)
  | [], b, j => by simp [maxExps]
  | _ :: _, [], j => by simp [maxExps]
  | x :: a, y :: b, 0 => by simp [maxExps]
  | x :: a, y :: b, j + 1 => by
    simp only [maxExps, List.getD_cons_succ]; exact getD_maxExps a b j

/-- The maximum exponent of every coordinate over the polynomials `ps`, in one pass over their
terms: entry `j` is `degreeAt j ps` (`getD_degrees`). -/
def degrees (ps : List ListPoly) : List Nat :=
  ps.foldl (fun d p => p.foldl (fun d t => maxExps d t.1) d) []

/-- Entry `j` of `degrees ps`, with zero default, is `degreeAt j ps`. -/
theorem getD_degrees (ps : List ListPoly) (j : Nat) : (degrees ps).getD j 0 = degreeAt j ps := by
  have term : ∀ (p : ListPoly) (d : List Nat),
      (p.foldl (fun d t => maxExps d t.1) d).getD j 0 = max (d.getD j 0) (ListPoly.lastDegree j p) := by
    intro p
    induction p with
    | nil => intro d; simp [ListPoly.lastDegree]
    | cons t p ih =>
      intro d
      simp only [List.foldl_cons, ih, getD_maxExps, ListPoly.lastDegree, List.foldr_cons,
        ListPoly.lastExp, Nat.max_assoc]
  have poly : ∀ (ps : List ListPoly) (d : List Nat),
      (ps.foldl (fun d p => p.foldl (fun d t => maxExps d t.1) d) d).getD j 0 =
        max (d.getD j 0) (degreeAt j ps) := by
    intro ps
    induction ps with
    | nil => intro d; simp [degreeAt]
    | cons p ps ih => intro d; simp only [List.foldl_cons, ih, term, degreeAt, List.foldr_cons, Nat.max_assoc]
  rw [degrees, poly]; simp

/-- Whether eliminating coordinate `j` of the normalized matrix `φ` as
coordinate `m` is worth an attempt: it has a Gauss pivot, whose work is
capped; or its degree exceeds two, a cheap decline; or `pointBoundOf` times
the size of `φ`, `size = (Formula.nodeCount φ, Formula.termCount φ)`, fits the
node and term budgets. A size decline still builds
output up to the budget, so a predicted one is not attempted. `ps` lists the
distinct atom polynomials of `φ`, `ds` their `degrees`, as an array, and `eqs` the
restricting equations of `φ` (`Gauss.equations`). The degree at `j` is read from `ds`,
and the point bound from the images of `ps` and `eqs` under the exchange of `j` and
`m`. When every exponent vector of `φ` is longer than `j`
and `m`, as on a valid matrix, the exchange is injective, so these are the
distinct atom polynomials and the equations of the exchanged matrix. -/
def feasible (m : Nat) (eqs ps : List ListPoly) (ds : Array Nat)
    (size : Nat × Nat) (budget : Budget) (j : Nat) : Bool :=
  Order.pivot eqs j m || decide (2 < ds.getD j 0) ||
    let swap (p : ListPoly) := if j = m then p else ListPoly.swap j m p
    let k := pointBoundOf m (eqs.map swap) (ps.map swap)
    decide (k * size.1 ≤ budget.maxNodes) && decide (k * size.2 ≤ budget.maxTerms)

/-- The candidates for eliminating coordinate `n + b` of a block starting at
`n`: by `Order.orderBy` those that are `feasible`, or only `n + b` when
`budget.reorder` is off. The distinct atom polynomials, the restricting equations and
the size of the normalized matrix are computed once, and so are the degrees of every
coordinate, in one pass over those polynomials into an array read in constant time
(`degrees`, `getD_degrees`). `Order.orderBy` ranks by these degrees and the equations'
pivots, and `feasible` uses them for its pivot test and degree cutoff and the
polynomials and equations for its point bound. -/
def candidates (q : Quantifier) (n b : Nat) (slots : List Nat) (φ : Formula) (budget : Budget) :
    List Nat :=
  if budget.reorder then
    let ψ := Formula.normalizeAtoms φ
    let ps := ListPoly.distinct (Formula.polys ψ)
    let ds := (degrees ps).toArray
    let size := (Formula.nodeCount ψ, Formula.termCount ψ)
    let eqs := Gauss.equations (q == .forallReal) ψ
    (Order.orderBy n b slots eqs (ds.getD · 0)).filter (feasible (n + b) eqs ps ds size budget)
  else [n + b]

/-- The candidates for the step of a block starting at `n` that eliminates
coordinate `n + b`, under the plan `order`: its head alone when that is a
coordinate of the block, and otherwise `candidates`. Which coordinate a step
eliminates affects only whether elimination succeeds, so a plan computed
outside the kernel lets the kernel skip the ranking. -/
def planned (q : Quantifier) (n b : Nat) (slots : List Nat) (φ : Formula) (budget : Budget) :
    List Nat → List Nat
  | j :: _ => if n ≤ j && j ≤ n + b then [j] else candidates q n b slots φ budget
  | [] => candidates q n b slots φ budget

/-- Eliminate a block of `b` quantifiers `q` over the free arity `n`, the
candidates of each step (`planned` from the head of `order`) tried in turn.
`slots[i]` is the source binder of coordinate `n + i`; an exchange moves the
innermost binder to the slot of the one eliminated. A residual keeps the
block's remaining quantifiers. Compiled code keeps the slots in an array
(`elimBlock_eq_elimBlockImpl`). -/
noncomputable def elimBlock (q : Quantifier) (n : Nat) (budget : Budget) :
    Nat → List Nat → List Nat → Formula → Outcome
  | 0, _, _, φ => .success φ
  | b + 1, slots, order, φ =>
    if ¬ φ.Valid (n + b + 1) then .residual (List.replicate (b + 1) q) φ .malformed else
    match elimFirst q (n + b) φ budget (fun j => slots.getD (j - n) j)
        (planned q n b slots φ budget order) with
    | .success (j, ψ) =>
      elimBlock q n budget b ((slots.set (j - n) (slots.getD b (n + b))).take b) order.tail ψ
    | .declined r => .residual (List.replicate (b + 1) q) φ r

/-- `candidates` for slots held in an array, listed only when ranking, whose
`Θ(b)` work per step covers the copy. -/
def candidatesAt (q : Quantifier) (n b : Nat) (slots : Array Nat) (φ : Formula)
    (budget : Budget) : List Nat :=
  if budget.reorder then candidates q n b slots.toList φ budget else [n + b]

/-- `planned` for slots held in an array. -/
def plannedAt (q : Quantifier) (n b : Nat) (slots : Array Nat) (φ : Formula) (budget : Budget) :
    List Nat → List Nat
  | j :: _ => if n ≤ j && j ≤ n + b then [j] else candidatesAt q n b slots φ budget
  | [] => candidatesAt q n b slots φ budget

/-- `candidatesAt` on an array of slots and `candidates` on its list give the same coordinates:
with reordering on, the ranked coordinates of the block that pass the feasibility test, and
with reordering off, the last coordinate `n + b` alone. -/
theorem candidatesAt_eq (q : Quantifier) (n b : Nat) (slots : Array Nat) (φ : Formula)
    (budget : Budget) : candidatesAt q n b slots φ budget = candidates q n b slots.toList φ budget := by
  unfold candidatesAt candidates
  split <;> rfl

/-- `plannedAt` on an array of slots and `planned` on its list give the same candidates. A head
of `order` in the block is the sole candidate. Otherwise, with reordering enabled, the candidates
are the ranked coordinates that pass the feasibility test. With reordering disabled, the sole
fallback is `n + b`. -/
theorem plannedAt_eq (q : Quantifier) (n b : Nat) (slots : Array Nat) (φ : Formula)
    (budget : Budget) (order : List Nat) :
    plannedAt q n b slots φ budget order = planned q n b slots.toList φ budget order := by
  cases order <;> simp only [plannedAt, planned, candidatesAt_eq]

/-- The ranked coordinates of `candidates` before its `feasible` filter, and that filter. -/
def ranking (q : Quantifier) (n b : Nat) (slots : List Nat) (φ : Formula) (budget : Budget) :
    List Nat × (Nat → Bool) :=
  if budget.reorder then
    let ψ := Formula.normalizeAtoms φ
    let ps := ListPoly.distinct (Formula.polys ψ)
    let ds := (degrees ps).toArray
    let size := (Formula.nodeCount ψ, Formula.termCount ψ)
    let eqs := Gauss.equations (q == .forallReal) ψ
    (Order.orderBy n b slots eqs (ds.getD · 0), feasible (n + b) eqs ps ds size budget)
  else ([n + b], fun _ => true)

/-- `candidates` keeps the coordinates ranked by `ranking` that pass its feasibility filter; with
reordering off, the ranking is the last coordinate `n + b` alone and the filter accepts it. -/
theorem candidates_eq_ranking (q : Quantifier) (n b : Nat) (slots : List Nat) (φ : Formula)
    (budget : Budget) :
    candidates q n b slots φ budget =
      (ranking q n b slots φ budget).1.filter (ranking q n b slots φ budget).2 := by
  unfold candidates ranking
  split <;> simp

/-- `elimFirstFrom` over the candidates of `js` that satisfy `p`, testing each only when the
loop reaches it (`elimFirstWhere_eq`). -/
def elimFirstWhere (q : Quantifier) (m : Nat) (φ : Formula) (budget : Budget)
    (name : Nat → Nat) (p : Nat → Bool) : Option (Nat × Reason) → List Nat →
    ElimResult (Nat × Formula)
  | first, [] => elimFirstFrom q m φ budget name first []
  | first, j :: js =>
    if p j then
      match elimQuant q m (Formula.swapTo j m φ) budget with
      | .success ψ => .success (j, ψ)
      | .declined r => elimFirstWhere q m φ budget name p (first.or (some (j, r))) js
    else elimFirstWhere q m φ budget name p first js

/-- `elimFirstWhere` with the filter `p` is `elimFirstFrom` on the candidates satisfying `p`. -/
theorem elimFirstWhere_eq (q : Quantifier) (m : Nat) (φ : Formula) (budget : Budget)
    (name : Nat → Nat) (p : Nat → Bool) : ∀ (js : List Nat) (first : Option (Nat × Reason)),
    elimFirstWhere q m φ budget name p first js = elimFirstFrom q m φ budget name first (js.filter p)
  | [], _ => rfl
  | j :: js, first => by
    unfold elimFirstWhere
    by_cases h : p j
    · simp only [h, ite_true, List.filter_cons_of_pos h, elimFirstFrom]
      split <;> simp_all [elimFirstWhere_eq q m φ budget name p js]
    · simp only [h, Bool.false_eq_true, ite_false, List.filter_cons_of_neg h]
      exact elimFirstWhere_eq q m φ budget name p js first

/-- `elimFirst` on `plannedAt`, which tests a ranked candidate's feasibility only when the
loop reaches it, so a step whose first candidate succeeds pays for one `feasible` test
rather than one per coordinate of the block (`elimPlanned_eq`). -/
def elimPlanned (q : Quantifier) (n b : Nat) (slots : Array Nat) (φ : Formula)
    (budget : Budget) (name : Nat → Nat) (order : List Nat) : ElimResult (Nat × Formula) :=
  let ranked := fun _ : Unit =>
    let (js, p) := ranking q n b slots.toList φ budget
    elimFirstWhere q (n + b) φ budget name p none js
  match order with
  | j :: _ => if n ≤ j && j ≤ n + b then elimFirstFrom q (n + b) φ budget name none [j] else ranked ()
  | [] => ranked ()

/-- `elimPlanned` and `elimFirst` on the candidates of `plannedAt` try the same candidates. A
head of `order` in the block is the sole candidate. Otherwise, with reordering enabled, the
candidates are the ranked coordinates that pass the feasibility test. With reordering disabled,
the sole fallback is `n + b`. Both return the same first successful candidate and its formula, or
the same decline. -/
theorem elimPlanned_eq (q : Quantifier) (n b : Nat) (slots : Array Nat) (φ : Formula)
    (budget : Budget) (name : Nat → Nat) (order : List Nat) :
    elimPlanned q n b slots φ budget name order =
      elimFirst q (n + b) φ budget name (plannedAt q n b slots φ budget order) := by
  have hc : elimFirstWhere q (n + b) φ budget name (ranking q n b slots.toList φ budget).2 none
      (ranking q n b slots.toList φ budget).1 =
      elimFirst q (n + b) φ budget name (candidatesAt q n b slots φ budget) := by
    rw [elimFirstWhere_eq, candidatesAt_eq, candidates_eq_ranking, elimFirst_eq_elimFirstImpl]
    rfl
  cases order with
  | nil => simpa [elimPlanned, plannedAt] using hc
  | cons j js =>
    simp only [elimPlanned, plannedAt]
    split
    · rw [elimFirst_eq_elimFirstImpl]; rfl
    · simpa using hc

/-- `Array.getD` agrees with `List.getD` on the array's list. -/
theorem getD_toList (a : Array Nat) (i d : Nat) : a.getD i d = a.toList.getD i d := by
  simp [List.getD_eq_getElem?_getD]

/-- `elimBlock` with the slots in an array, so that each step reads a slot, exchanges
one and drops the last in constant time. -/
def elimBlockAt (q : Quantifier) (n : Nat) (budget : Budget) :
    Nat → Array Nat → List Nat → Formula → Outcome
  | 0, _, _, φ => .success φ
  | b + 1, slots, order, φ =>
    if ¬ φ.Valid (n + b + 1) then .residual (List.replicate (b + 1) q) φ .malformed else
    match elimPlanned q n b slots φ budget (fun j => slots.getD (j - n) j) order with
    | .success (j, ψ) =>
      elimBlockAt q n budget b ((slots.setIfInBounds (j - n) (slots.getD b (n + b))).shrink b)
        order.tail ψ
    | .declined r => .residual (List.replicate (b + 1) q) φ r

/-- With the slots in an array for `elimBlockAt` and in a list for `elimBlock`, both return the
same eliminated formula or the same residual containing the remaining block, the current matrix,
and the reason that validation or elimination declined. -/
theorem elimBlockAt_eq (q : Quantifier) (n : Nat) (budget : Budget) (b : Nat) :
    ∀ (slots : Array Nat) (order : List Nat) (φ : Formula),
      elimBlockAt q n budget b slots order φ = elimBlock q n budget b slots.toList order φ := by
  induction b with
  | zero => intro _ _ _; rfl
  | succ b ih =>
    intro slots order φ
    simp only [elimBlockAt, elimBlock, elimPlanned_eq, plannedAt_eq, getD_toList]
    split
    · rfl
    · cases elimFirst q (n + b) φ budget (fun j => slots.toList.getD (j - n) j)
          (planned q n b slots.toList φ budget order) with
      | success x =>
        obtain ⟨j, ψ⟩ := x
        simp only
        rw [ih, Array.toList_shrink, Array.toList_setIfInBounds]
      | declined r => rfl

/-- `elimBlock` on an array of slots. -/
def elimBlockImpl (q : Quantifier) (n : Nat) (budget : Budget) (b : Nat) (slots order : List Nat)
    (φ : Formula) : Outcome :=
  elimBlockAt q n budget b slots.toArray order φ

/-- `elimBlockImpl` eliminates a block of like quantifiers with the same result formula or
residual as `elimBlock`, holding the source binders in an array. -/
@[csimp] theorem elimBlock_eq_elimBlockImpl : @elimBlock = @elimBlockImpl := by
  funext q n budget b slots order φ
  rw [elimBlockImpl, elimBlockAt_eq, List.toList_toArray]

/-- The maximal blocks of like quantifiers of a prefix, outermost first. -/
def blocks : List Quantifier → List (Quantifier × Nat)
  | [] => []
  | q :: qs =>
    match blocks qs with
    | (q', b) :: bs => if q == q' then (q, b + 1) :: bs else (q, 1) :: (q', b) :: bs
    | [] => [(q, 1)]

/-- The quantifier `q` prepended to the blocks `bs`, as in `blocks`. -/
def addBlock (q : Quantifier) : List (Quantifier × Nat) → List (Quantifier × Nat)
  | (q', b) :: bs => if q == q' then (q, b + 1) :: bs else (q, 1) :: (q', b) :: bs
  | [] => [(q, 1)]

/-- `blocks` as a right fold, which compiled code runs at bounded native stack
(`blocks_eq_blocksImpl`). -/
def blocksImpl (qs : List Quantifier) : List (Quantifier × Nat) := foldrCut addBlock [] 64 qs

/-- `blocksImpl` groups adjacent equal quantifiers of a prefix into the same maximal blocks,
outermost first, as `blocks`. -/
@[csimp] theorem blocks_eq_blocksImpl : @blocks = @blocksImpl := by
  funext qs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [blocks, blocksImpl, foldrCut_eq, List.foldr_cons] at ih ⊢
    rw [← ih]
    cases blocks qs <;> rfl

/-- Eliminate the blocks `bs` over the free arity `n`, innermost first, under
the plan `plan`, one elimination order per block of `bs`. -/
def qeBlocks (n : Nat) (budget : Budget) :
    List (Quantifier × Nat) → List (List Nat) → Formula → Outcome
  | [], _, φ => .success φ
  | (q, b) :: bs, plan, φ =>
    match qeBlocks (n + b) budget bs plan.tail φ with
    | .success ψ => elimBlock q n budget b ((List.range b).map (n + ·)) (plan.headD []) ψ
    | .residual qs' ψ r => .residual (List.replicate b q ++ qs') ψ r

/-- One block step of `qeBlocks`: a quantifier, the block's length, the free arity below it and
its elimination order. -/
abbrev BlockStep := Quantifier × Nat × Nat × List Nat

/-- The steps of the blocks `bs` over the free arity `n` under `plan`, innermost first, before
`acc`. -/
def blockSteps (n : Nat) : List (Quantifier × Nat) → List (List Nat) → List BlockStep →
    List BlockStep
  | [], _, acc => acc
  | (q, b) :: bs, plan, acc => blockSteps (n + b) bs plan.tail ((q, b, n, plan.headD []) :: acc)

/-- `blockSteps n bs plan acc` lists the block steps innermost first, attaches each block's plan
entry or `[]` if missing, and appends `acc`. -/
theorem blockSteps_acc (n : Nat) (bs : List (Quantifier × Nat)) (plan : List (List Nat))
    (acc : List BlockStep) : blockSteps n bs plan acc = blockSteps n bs plan [] ++ acc := by
  induction bs generalizing n plan acc with
  | nil => rfl
  | cons qb bs ih =>
    obtain ⟨q, b⟩ := qb
    simp only [blockSteps]
    rw [ih, ih (acc := [_])]
    simp

/-- Run one block step on the outcome of the blocks inside it. -/
def blockStep (budget : Budget) : Outcome → BlockStep → Outcome
  | .success ψ, (q, b, n, order) => elimBlock q n budget b ((List.range b).map (n + ·)) order ψ
  | .residual qs' ψ r, (q, b, _, _) => .residual (List.replicate b q ++ qs') ψ r

/-- `qeBlocks` as a left fold over the steps, innermost first, which compiled code runs at
constant native stack (`qeBlocks_eq_qeBlocksImpl`). -/
def qeBlocksImpl (n : Nat) (budget : Budget) (bs : List (Quantifier × Nat))
    (plan : List (List Nat)) (φ : Formula) : Outcome :=
  (blockSteps n bs plan []).foldl (blockStep budget) (.success φ)

/-- `qeBlocksImpl` eliminates the blocks innermost first under the plan with the same result as
`qeBlocks`: the same quantifier-free formula, or the same residual prefix, matrix and reason. -/
@[csimp] theorem qeBlocks_eq_qeBlocksImpl : @qeBlocks = @qeBlocksImpl := by
  funext n budget bs plan φ
  induction bs generalizing n plan with
  | nil => rfl
  | cons qb bs ih =>
    obtain ⟨q, b⟩ := qb
    simp only [qeBlocksImpl, blockSteps] at ih ⊢
    rw [blockSteps_acc, List.foldl_append, ← ih, qeBlocks]
    simp only [List.foldl_cons, List.foldl_nil]
    split <;> rename_i h <;> rw [h] <;> rfl

/-- Eliminate the prefix `qs` over the free arity `n`, innermost block first,
without validating the matrix. -/
def qeAux (n : Nat) (qs : List Quantifier) (φ : Formula) (budget : Budget)
    (plan : List (List Nat) := []) : Outcome :=
  qeBlocks n budget (blocks qs) plan φ

/-- Eliminate the prefix `qs` over the free arity `n`, innermost block first. The
optional `plan` lists block orders, outermost first. At each step, a plan head
in the current block is the sole candidate and names a coordinate in the
current matrix. Otherwise the driver tries the ranked candidates
(`Order.orderBy`) that pass the feasibility check when `budget.reorder` is on,
or the innermost binder when it is off. The matrix must have arity
`n + qs.length`. -/
def qe (n : Nat) (qs : List Quantifier) (φ : Formula) (budget : Budget := {})
    (plan : List (List Nat) := []) : Outcome :=
  if φ.Valid (n + qs.length) then qeAux n qs φ budget plan else .residual qs φ .malformed

/-- Closed evaluation of a list-form formula with every atom constant. -/
def evalClosed : Formula → Bool
  | .atom p c => evalCmp c (p.foldr (fun t s => t.2 + s) 0)
  | .tt => true
  | .ff => false
  | .not p => !evalClosed p
  | .and p q => evalClosed p && evalClosed q
  | .or p q => evalClosed p || evalClosed q
  | .iff p q =>
    let a := evalClosed p
    let b := evalClosed q
    (!a || b) && (!b || a)

/-- The sum of the coefficients of `p`, by a left fold. -/
def coeffSum (p : ListPoly) : Int := p.foldl (fun s t => s + t.2) 0

/-- `coeffSum p` is the right-fold sum of the coefficients of `p`. -/
theorem coeffSum_eq (p : ListPoly) : coeffSum p = p.foldr (fun t s => t.2 + s) 0 := by
  suffices h : ∀ b : Int, p.foldl (fun s t => s + t.2) b = b + p.foldr (fun t s => t.2 + s) 0 by
    simpa [coeffSum] using h 0
  induction p with
  | nil => simp
  | cons t p ih => intro b; simp only [List.foldl_cons, List.foldr_cons, ih]; omega

/-- `evalClosed` is `signEval` with each atom polynomial given the sum of its coefficients. -/
theorem evalClosed_eq_signEval (φ : Formula) : evalClosed φ = signEval coeffSum φ := by
  induction φ <;> simp only [evalClosed, signEval, coeffSum_eq, *]

/-- `evalClosed` at bounded native stack (`evalClosed_eq_evalClosedImpl`). -/
@[inline] def evalClosedImpl (φ : Formula) : Bool := signEval coeffSum φ

/-- `evalClosedImpl` gives the same Boolean value as `evalClosed`, each atom compared at the sum
of its polynomial's coefficients, at bounded native stack. -/
@[csimp] theorem evalClosed_eq_evalClosedImpl : @evalClosed = @evalClosedImpl := by
  funext φ; exact evalClosed_eq_signEval φ

/-- Decide a sentence: eliminate every quantifier and evaluate. -/
def decide? (qs : List Quantifier) (φ : Formula) (budget : Budget := {})
    (plan : List (List Nat) := []) : Option Bool :=
  match qe 0 qs φ budget plan with
  | .success ψ => some (evalClosed ψ)
  | .residual .. => none

/-- A formula with quantifiers under connectives, its leaves list-form
matrices. A leaf under `k` binders of a tree of arity `n` has arity `n + k`. -/
inductive Tree where
  /-- A quantifier-free matrix. -/
  | body (φ : Formula)
  /-- The negation of `t`. -/
  | not (t : Tree)
  /-- The conjunction of `s` and `t`. -/
  | and (s t : Tree)
  /-- The disjunction of `s` and `t`. -/
  | or (s t : Tree)
  /-- The biconditional of `s` and `t`. -/
  | iff (s t : Tree)
  /-- The quantifier `q` binding a new last coordinate in `t`. -/
  | quant (q : Quantifier) (t : Tree)
  deriving Repr

/-- Eliminate every quantifier of a tree of arity `n`, innermost subformulas
first, so each elimination sees only the variables in scope there. -/
def nested (n : Nat) (t : Tree) (budget : Budget := {}) : ElimResult Formula :=
  match t with
  | .body φ => if φ.Valid n then .success φ else .declined .malformed
  | .not t =>
    match nested n t budget with
    | .success ψ => .success (mkNot ψ)
    | .declined r => .declined r
  | .and s t =>
    match nested n s budget with
    | .success ψ =>
      match nested n t budget with
      | .success χ => .success (mkAnd ψ χ)
      | .declined r => .declined r
    | .declined r => .declined r
  | .or s t =>
    match nested n s budget with
    | .success ψ =>
      match nested n t budget with
      | .success χ => .success (mkOr ψ χ)
      | .declined r => .declined r
    | .declined r => .declined r
  | .iff s t =>
    match nested n s budget with
    | .success ψ =>
      match nested n t budget with
      | .success χ => .success (mkIff ψ χ)
      | .declined r => .declined r
    | .declined r => .declined r
  | .quant q t =>
    match nested (n + 1) t budget with
    | .success ψ => elimQuant q n ψ budget
    | .declined r => .declined r

/-- Connective, quantifier and leaf-formula nodes of a tree. -/
def Tree.nodeCount : Tree → Nat
  | .body φ => Formula.nodeCount φ
  | .not t | .quant _ t => t.nodeCount + 1
  | .and s t | .or s t | .iff s t => s.nodeCount + t.nodeCount + 1

/-- `Tree.nodeCount` of the trees `todo`, added to `acc`, at constant native stack
(`Tree.countGo_cons`). -/
def Tree.countGo : List Tree → Nat → Nat
  | [], acc => acc
  | .body φ :: todo, acc => countGo todo (acc + Formula.nodeCount φ)
  | .not t :: todo, acc | .quant _ t :: todo, acc => countGo (t :: todo) (acc + 1)
  | .and s t :: todo, acc | .or s t :: todo, acc | .iff s t :: todo, acc =>
    countGo (s :: t :: todo) (acc + 1)
termination_by todo => (todo.map sizeOf).sum
decreasing_by all_goals (simp_wf; try omega)

/-- `countGo` on a list headed by `t` adds `t.nodeCount` to the accumulator and counts the
rest. -/
theorem Tree.countGo_cons :
    ∀ (t : Tree) (todo : List Tree) (acc : Nat),
      countGo (t :: todo) acc = countGo todo (acc + t.nodeCount)
  | .body _, _, _ => by rw [countGo, nodeCount]
  | .not t, todo, acc | .quant _ t, todo, acc => by
    rw [countGo, countGo_cons t, nodeCount]; congr 1; omega
  | .and s t, todo, acc | .or s t, todo, acc | .iff s t, todo, acc => by
    rw [countGo, countGo_cons s, countGo_cons t, nodeCount]; congr 1; omega

/-- `Tree.nodeCount`, recursing natively to depth `k` and counting the subtrees below it with
`countGo` (`Tree.countCut_eq`). -/
def Tree.countCut : Nat → @& Tree → Nat
  | 0, t => countGo [t] 0
  | _ + 1, .body φ => Formula.nodeCount φ
  | k + 1, .not t | k + 1, .quant _ t => countCut k t + 1
  | k + 1, .and s t | k + 1, .or s t | k + 1, .iff s t => countCut k s + countCut k t + 1

/-- For every cutoff `k`, `Tree.countCut k t` is the node count of `t`: its connective and
quantifier nodes plus the nodes of its leaf matrices. -/
theorem Tree.countCut_eq : ∀ (k : Nat) (t : Tree), countCut k t = t.nodeCount
  | 0, t => by rw [countCut, countGo_cons, countGo, Nat.zero_add]
  | _ + 1, .body _ => rfl
  | k + 1, .not t | k + 1, .quant _ t => by rw [countCut, countCut_eq k t, nodeCount]
  | k + 1, .and s t | k + 1, .or s t | k + 1, .iff s t => by
    rw [countCut, countCut_eq k s, countCut_eq k t, nodeCount]

/-- `Tree.nodeCount` at bounded native stack (`Tree.nodeCount_eq_nodeCountImpl`). -/
@[inline] def Tree.nodeCountImpl (t : Tree) : Nat := countCut 64 t

/-- Both count the connective and quantifier nodes of the tree plus the syntax nodes in its leaf
matrices. `Tree.nodeCountImpl` bounds the native stack used for traversal. -/
@[csimp] theorem Tree.nodeCount_eq_nodeCountImpl : @Tree.nodeCount = @Tree.nodeCountImpl := by
  funext t; exact (Tree.countCut_eq 64 t).symm

/-- Decide a closed tree by nested elimination. Compiled code runs `decideTreeImpl`
(`decideTree_eq_decideTreeImpl`). -/
noncomputable def decideTree (t : Tree) (budget : Budget := {}) : Option Bool :=
  match nested 0 t budget with
  | .success ψ => some (evalClosed ψ)
  | .declined _ => none

/-- An outcome of `nested` with the value of `evalClosed` on its formula. -/
def withVal : ElimResult Formula → ElimResult (Formula × Bool)
  | .success ψ => .success (ψ, evalClosed ψ)
  | .declined r => .declined r

/-- `evalClosed` of `mkNot φ` is the negation of `evalClosed φ`. -/
theorem evalClosed_mkNot (φ : Formula) : evalClosed (mkNot φ) = !evalClosed φ := by
  cases φ <;> rfl

/-- `evalClosed` of `mkAnd φ ψ` is the conjunction of the values of `φ` and `ψ`. -/
theorem evalClosed_mkAnd (φ ψ : Formula) :
    evalClosed (mkAnd φ ψ) = (evalClosed φ && evalClosed ψ) := by
  cases φ <;> cases ψ <;> simp [mkAnd, evalClosed]

/-- `evalClosed` of `mkOr φ ψ` is the disjunction of the values of `φ` and `ψ`. -/
theorem evalClosed_mkOr (φ ψ : Formula) :
    evalClosed (mkOr φ ψ) = (evalClosed φ || evalClosed ψ) := by
  cases φ <;> cases ψ <;> simp [mkOr, evalClosed]

/-- `evalClosed` of `mkIff φ ψ` is the equality of the values of `φ` and `ψ`. -/
theorem evalClosed_mkIff (φ ψ : Formula) :
    evalClosed (mkIff φ ψ) = (evalClosed φ == evalClosed ψ) := by
  cases φ <;> cases ψ <;> simp [mkIff, evalClosed, evalClosed_mkNot] <;> grind

/-- `nested` with the value of `evalClosed` on its output (`nestedVal_eq`), computed from
the values of the subformulas. Each connective node of the tree, a biconditional
included, takes constant time beyond its children; a leaf matrix, and each output of `elimQuant`, is evaluated by `evalClosed`.
The values of both sides of a connective are computed, where `evalClosed` on the output
could skip one. -/
def nestedVal (n : Nat) (t : Tree) (budget : Budget := {}) : ElimResult (Formula × Bool) :=
  match t with
  | .body φ => if φ.Valid n then .success (φ, evalClosed φ) else .declined .malformed
  | .not t =>
    match nestedVal n t budget with
    | .success (ψ, v) => .success (mkNot ψ, !v)
    | .declined r => .declined r
  | .and s t =>
    match nestedVal n s budget with
    | .success (ψ, v) =>
      match nestedVal n t budget with
      | .success (χ, w) => .success (mkAnd ψ χ, v && w)
      | .declined r => .declined r
    | .declined r => .declined r
  | .or s t =>
    match nestedVal n s budget with
    | .success (ψ, v) =>
      match nestedVal n t budget with
      | .success (χ, w) => .success (mkOr ψ χ, v || w)
      | .declined r => .declined r
    | .declined r => .declined r
  | .iff s t =>
    match nestedVal n s budget with
    | .success (ψ, v) =>
      match nestedVal n t budget with
      | .success (χ, w) =>
        .success (mkIff ψ χ, v == w)
      | .declined r => .declined r
    | .declined r => .declined r
  | .quant q t =>
    match nestedVal (n + 1) t budget with
    | .success (ψ, _) => withVal (elimQuant q n ψ budget)
    | .declined r => .declined r

/-- `nestedVal` pairs a successful result of innermost-first elimination of the quantifiers of
`t` with its Boolean value at the all-ones assignment, and propagates a decline unchanged. -/
theorem nestedVal_eq (n : Nat) (t : Tree) (budget : Budget) :
    nestedVal n t budget = withVal (nested n t budget) := by
  induction t generalizing n with
  | body φ => simp only [nestedVal, nested]; split <;> rfl
  | not t ih =>
    simp only [nestedVal, nested, ih]
    cases nested n t budget <;> simp [withVal, evalClosed_mkNot]
  | and s t ihs iht | or s t ihs iht | iff s t ihs iht =>
    simp only [nestedVal, nested, ihs, iht]
    cases nested n s budget <;> cases nested n t budget <;>
      simp [withVal, evalClosed_mkAnd, evalClosed_mkOr, evalClosed_mkIff]
  | quant q t ih =>
    simp only [nestedVal, nested, ih]
    cases nested (n + 1) t budget <;> rfl

end Kernel

/-! # Interruptible drivers

Meta-level callers run the eliminators below with `tick := Core.checkSystem`,
so heartbeat limits and cancellation take effect between elimination steps.
At `Id` with `tick := pure ()` each is its `Kernel` counterpart, which the
kernel replays. -/

/-- `Kernel.disjunctsFrom`, running `tick` before each test point's substitution,
except the first when `ticked` holds (its caller has run it). -/
def disjunctsFromM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (φ : Kernel.Slotted)
    (u : Nat) (budget : Budget) (ticked : Bool) :
    Array (Option (ListPoly × ListPoly.Quadratic)) → Option (Root × Kernel.Shared) →
      List TestPoint → Nat → Nat → List Formula → m (ElimResult (List Formula))
  | _, _, [], _, _, acc => pure (.success acc.reverse)
  | qs, last, t :: ts, nodes, terms, acc => do
    unless ticked do tick
    let sh := Kernel.Shared.start last t.point
    match Kernel.substituteSlots n t.point sh budget.maxTerms φ terms qs (Array.replicate u none) with
    | (none, _, _) => pure (.declined .termBudget)
    | (some (s, subst), qs, ss) =>
    let d := mkAnd t.guard s
    let nodes := nodes + Kernel.addedNodes d
    let terms := subst + Formula.termCount t.guard
    if budget.maxNodes < nodes then pure (.declined .nodeBudget)
    else if budget.maxTerms < terms then pure (.declined .termBudget)
    else
    let last := Kernel.Shared.next t.point sh ss
    disjunctsFromM tick n φ u budget false qs last ts nodes terms (d :: acc)

/-- At `Id` with `tick := pure ()` and either value of `ticked`, `disjunctsFromM` returns the same
guarded disjuncts after the reversed list `acc`, or the same budget decline, as
`Kernel.disjunctsFromOnto`. -/
theorem disjunctsFromM_id (n : Nat) (φ : Kernel.Slotted) (u : Nat) (budget : Budget) :
    ∀ (ticked : Bool) (pts : List TestPoint) (qs : Array (Option (ListPoly × ListPoly.Quadratic)))
      (last : Option (Root × Kernel.Shared)) (nodes terms : Nat) (acc : List Formula),
      Id.run (disjunctsFromM (pure ()) n φ u budget ticked qs last pts nodes terms acc) =
        Kernel.disjunctsFromOnto n φ u budget qs last pts nodes terms acc
  | _, [], _, _, _, _, _ => rfl
  | ticked, t :: ts, qs, last, nodes, terms, acc => by
    have e : Id.run (disjunctsFromM (pure ()) n φ u budget ticked qs last (t :: ts) nodes terms acc) =
        Id.run (disjunctsFromM (pure ()) n φ u budget false qs last (t :: ts) nodes terms acc) := by
      cases ticked <;> rfl
    rw [e]
    simp only [disjunctsFromM, Kernel.disjunctsFromOnto, Bool.false_eq_true, ↓reduceIte, pure_bind]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact disjunctsFromM_id n φ u budget false ts _ _ _ _ _

/-- `Kernel.disjuncts`, running `tick` before each test point's substitution, and
sharing coefficients and signs between equal atom polynomials as
`Kernel.disjunctsImpl` does. The slots are assigned after the first tick. -/
def disjunctsM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (φ : Formula)
    (budget : Budget) (pts : List TestPoint) (nodes terms : Nat) : m (ElimResult (List Formula)) :=
  match pts with
  | [] => pure (.success [])
  | _ => do
    tick
    let r := Kernel.slotted φ {}
    disjunctsFromM tick n r.1 r.2.size budget true (Array.replicate r.2.size none) none pts nodes terms
      []

/-- At `Id` with `tick := pure ()`, `disjunctsM` returns the same guarded disjuncts or budget
decline as `Kernel.disjuncts`. -/
theorem disjunctsM_id (n : Nat) (φ : Formula) (budget : Budget) (pts : List TestPoint)
    (nodes terms : Nat) :
    Id.run (disjunctsM (pure ()) n φ budget pts nodes terms) =
      Kernel.disjuncts n φ budget pts nodes terms := by
  unfold disjunctsM
  split
  · rfl
  · simp only [Id.run_bind]
    rw [disjunctsFromM_id, Kernel.disjunctsFromOnto_eq, Kernel.after_nil, Kernel.disjunctsFrom_eq,
      Kernel.erase_slotted]
    · intro i p q h
      simp [Array.getElem?_replicate] at h
    · intro _ _ h; cases h

/-- `Kernel.elimCore`, running `tick` before each test point's substitution. -/
def elimCoreM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (φ : Formula)
    (budget : Budget) (neg : Bool := false) : m (ElimResult Formula) :=
  if ¬ φ.Valid (n + 1) then pure (.declined .malformed) else
  let φ := Formula.normalizeAtoms φ
  let fits ψ :=
    let χ := if neg then mkNot ψ else ψ
    decide (Formula.nodeCount χ ≤ budget.maxNodes) &&
      decide (Formula.termCount χ ≤ budget.maxTerms)
  match (if 0 < budget.maxSteps then Gauss.eliminate? n budget.maxTerms fits φ else none) with
  | some ψ => pure (.success ψ)
  | none =>
  match Formula.offending? n 2 φ with
  | some (_, d) => pure (.declined (Kernel.degreeReason n d (0 < budget.maxSteps) φ))
  | none =>
    let pts := Kernel.elimSet n φ
    if budget.maxSteps < pts.length then pure (.declined .stepBudget)
    else do
      match ← disjunctsM tick n φ budget pts 0 0 with
      | .success ds => pure (.success (mkOrList ds))
      | .declined r => pure (.declined r)

/-- At `Id` with `tick := pure ()`, `elimCoreM` eliminates the last coordinate with the same
unsimplified formula or decline reason as `Kernel.elimCore`. -/
theorem elimCoreM_id (n : Nat) (φ : Formula) (budget : Budget) (neg : Bool) :
    Id.run (elimCoreM (pure ()) n φ budget neg) = Kernel.elimCore n φ budget neg := by
  unfold elimCoreM Kernel.elimCore
  by_cases h : φ.Valid (n + 1)
  · simp only [h, not_true_eq_false, ↓reduceIte]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · simp only [Id.run_bind, disjunctsM_id]
          split <;> rfl
  · simp only [h, not_false_eq_true, ↓reduceIte]
    rfl

/-- `Kernel.elimQuant`, running `tick` before each test point's substitution. -/
def elimQuantM {m : Type → Type} [Monad m] (tick : m Unit) (q : Quantifier) (n : Nat)
    (φ : Formula) (budget : Budget := {}) : m (ElimResult Formula) := do
  match q with
  | .existsReal =>
    match ← elimCoreM tick n φ budget with
    | .success ψ => pure (Kernel.checkSize budget (Formula.simplify ψ))
    | .declined r => pure (.declined r)
  | .forallReal =>
    match ← elimCoreM tick n (.not φ) budget true with
    | .success ψ => pure (Kernel.checkSize budget (Formula.simplify (mkNot ψ)))
    | .declined r => pure (.declined r)

/-- At `Id` with `tick := pure ()`, `elimQuantM` eliminates the quantifier `q` of the last
coordinate with the same simplified, size-checked formula or decline reason as
`Kernel.elimQuant`. -/
theorem elimQuantM_id (q : Quantifier) (n : Nat) (φ : Formula) (budget : Budget) :
    Id.run (elimQuantM (pure ()) q n φ budget) = Kernel.elimQuant q n φ budget := by
  cases q <;>
  · simp only [elimQuantM, Kernel.elimQuant, Kernel.elim, Kernel.elimForall, Id.run_bind,
      elimCoreM_id]
    split <;> rfl

/-- `Kernel.elimFirstFrom`, running `tick` before each candidate. -/
def elimFirstM {m : Type → Type} [Monad m] (tick : m Unit) (q : Quantifier) (k : Nat)
    (φ : Formula) (budget : Budget) (name : Nat → Nat) (first : Option (Nat × Reason)) :
    List Nat → m (ElimResult (Nat × Formula))
  | [] =>
    pure (.declined (match first with
      | some (j, r) => r.rename (name j)
      | none => .sizeEstimate))
  | j :: js => do
    tick
    match ← elimQuantM tick q k (Formula.swapTo j k φ) budget with
    | .success ψ => pure (.success (j, ψ))
    | .declined r => elimFirstM tick q k φ budget name (first.or (some (j, r))) js

/-- In `Id` with `tick := pure ()`, `elimFirstM` and `Kernel.elimFirstFrom` both return the first
successful candidate and its formula. If none succeeds, they return the retained reason renamed
for its source binder, or `.sizeEstimate` if no reason was retained. -/
theorem elimFirstM_id (q : Quantifier) (k : Nat) (φ : Formula) (budget : Budget)
    (name : Nat → Nat) (js : List Nat) :
    ∀ first, Id.run (elimFirstM (pure ()) q k φ budget name first js) =
      Kernel.elimFirstFrom q k φ budget name first js := by
  induction js with
  | nil => intro _; rfl
  | cons j js ih =>
    intro first
    simp only [elimFirstM, Kernel.elimFirstFrom, pure_bind, Id.run_bind, elimQuantM_id]
    split
    · rfl
    · exact ih _

/-- `elimFirstM` over the candidates of `js` that satisfy `p`, testing each only when the
loop reaches it (`elimFirstWhereM_eq`). -/
def elimFirstWhereM {m : Type → Type} [Monad m] (tick : m Unit) (q : Quantifier) (k : Nat)
    (φ : Formula) (budget : Budget) (name : Nat → Nat) (p : Nat → Bool) :
    Option (Nat × Reason) → List Nat → m (ElimResult (Nat × Formula))
  | first, [] => elimFirstM tick q k φ budget name first []
  | first, j :: js =>
    if p j then do
      tick
      match ← elimQuantM tick q k (Formula.swapTo j k φ) budget with
      | .success ψ => pure (.success (j, ψ))
      | .declined r => elimFirstWhereM tick q k φ budget name p (first.or (some (j, r))) js
    else elimFirstWhereM tick q k φ budget name p first js

/-- `elimFirstWhereM` with the filter `p` is `elimFirstM` on the candidates satisfying `p`. -/
theorem elimFirstWhereM_eq {m : Type → Type} [Monad m] (tick : m Unit) (q : Quantifier)
    (k : Nat) (φ : Formula) (budget : Budget) (name : Nat → Nat) (p : Nat → Bool) :
    ∀ (js : List Nat) (first : Option (Nat × Reason)),
      elimFirstWhereM tick q k φ budget name p first js =
        elimFirstM tick q k φ budget name first (js.filter p)
  | [], _ => rfl
  | j :: js, first => by
    unfold elimFirstWhereM
    by_cases h : p j
    · simp only [h, ite_true, List.filter_cons_of_pos h, elimFirstM, elimFirstWhereM_eq tick q k φ budget name p js]
    · simp only [h, Bool.false_eq_true, ite_false, List.filter_cons_of_neg h]
      exact elimFirstWhereM_eq tick q k φ budget name p js first

/-- `elimFirstM` on `Kernel.plannedAt`, testing a ranked candidate's feasibility only when
the loop reaches it, as `Kernel.elimPlanned` (`elimPlannedM_eq`). -/
def elimPlannedM {m : Type → Type} [Monad m] (tick : m Unit) (q : Quantifier) (n b : Nat)
    (slots : Array Nat) (φ : Formula) (budget : Budget) (name : Nat → Nat) (order : List Nat) :
    m (ElimResult (Nat × Formula)) :=
  let ranked := fun _ : Unit =>
    let (js, p) := Kernel.ranking q n b slots.toList φ budget
    elimFirstWhereM tick q (n + b) φ budget name p none js
  match order with
  | j :: _ =>
    if n ≤ j && j ≤ n + b then elimFirstM tick q (n + b) φ budget name none [j] else ranked ()
  | [] => ranked ()

/-- `elimPlannedM` and `elimFirstM` on the candidates of `Kernel.plannedAt` try the same
candidates. A head of `order` in the block is the sole candidate. Otherwise, with reordering
enabled, the candidates are the ranked coordinates that pass the feasibility test. With
reordering disabled, the sole fallback is `n + b`. Both return the same first successful
candidate and its formula, or the same decline. -/
theorem elimPlannedM_eq {m : Type → Type} [Monad m] (tick : m Unit) (q : Quantifier)
    (n b : Nat) (slots : Array Nat) (φ : Formula) (budget : Budget) (name : Nat → Nat)
    (order : List Nat) :
    elimPlannedM tick q n b slots φ budget name order =
      elimFirstM tick q (n + b) φ budget name none (Kernel.plannedAt q n b slots φ budget order) := by
  have hc : elimFirstWhereM tick q (n + b) φ budget name
      (Kernel.ranking q n b slots.toList φ budget).2 none (Kernel.ranking q n b slots.toList φ budget).1 =
      elimFirstM tick q (n + b) φ budget name none (Kernel.candidatesAt q n b slots φ budget) := by
    rw [elimFirstWhereM_eq, Kernel.candidatesAt_eq, Kernel.candidates_eq_ranking]
  cases order with
  | nil => simpa [elimPlannedM, Kernel.plannedAt] using hc
  | cons j js =>
    simp only [elimPlannedM, Kernel.plannedAt]
    split
    · rfl
    · simpa using hc

/-- `Kernel.elimBlock`, running `tick` before each step's candidate ranking, each
candidate and each test point, and `note j ψ` after each step that eliminates
coordinate `j`, leaving `ψ`. -/
def elimBlockM {m : Type → Type} [Monad m] (tick : m Unit) (note : Nat → Formula → m Unit)
    (q : Quantifier) (n : Nat) (budget : Budget) :
    Nat → Array Nat → List Nat → Formula → m Kernel.Outcome
  | 0, _, _, φ => pure (.success φ)
  | b + 1, slots, order, φ =>
    if ¬ φ.Valid (n + b + 1) then pure (.residual (List.replicate (b + 1) q) φ .malformed)
    else do
      tick
      match ← elimPlannedM tick q n b slots φ budget (fun j => slots.getD (j - n) j) order with
      | .success (j, ψ) =>
        note j ψ
        elimBlockM tick note q n budget b
          ((slots.setIfInBounds (j - n) (slots.getD b (n + b))).shrink b) order.tail ψ
      | .declined r => pure (.residual (List.replicate (b + 1) q) φ r)

/-- At `Id` with trivial `tick` and `note`, `elimBlockM` eliminates a block of like quantifiers
with the same result formula or residual as `Kernel.elimBlockAt`. -/
theorem elimBlockM_id (q : Quantifier) (n : Nat) (budget : Budget) (b : Nat)
    (slots : Array Nat) (order : List Nat) (φ : Formula) :
    Id.run (elimBlockM (pure ()) (fun _ _ => pure ()) q n budget b slots order φ) =
      Kernel.elimBlockAt q n budget b slots order φ := by
  induction b generalizing slots order φ with
  | zero => rfl
  | succ b ih =>
    unfold elimBlockM Kernel.elimBlockAt
    split
    · rfl
    · simp only [Id.run_bind, pure_bind, elimPlannedM_eq, Kernel.elimPlanned_eq, elimFirstM_id,
        Kernel.elimFirstFrom_eq]
      split
      · exact ih _ _ _
      · rfl

/-- The block steps `ss`, innermost first, from the outcome `r` of the blocks inside them, as
`Kernel.blockStep`, running `tick` and `note` as in `qeBlocksM`. -/
def qeStepsM {m : Type → Type} [Monad m] (tick : m Unit) (note : Nat → Nat → Formula → m Unit)
    (budget : Budget) : Kernel.Outcome → List Kernel.BlockStep → m Kernel.Outcome
  | r, [] => pure r
  | .success ψ, (q, b, n, order) :: ss => do
    let r ← elimBlockM tick (note n) q n budget b ((List.range b).map (n + ·)).toArray order ψ
    qeStepsM tick note budget r ss
  | .residual qs' ψ r, (q, b, _, _) :: ss =>
    qeStepsM tick note budget (.residual (List.replicate b q ++ qs') ψ r) ss

/-- At `Id` with trivial `tick` and `note`, `qeStepsM` is the left fold of `Kernel.blockStep`
over the steps. -/
theorem qeStepsM_id (budget : Budget) :
    ∀ (r : Kernel.Outcome) (ss : List Kernel.BlockStep),
      Id.run (qeStepsM (pure ()) (fun _ _ _ => pure ()) budget r ss) =
        ss.foldl (Kernel.blockStep budget) r
  | _, [] => rfl
  | .success ψ, (q, b, n, order) :: ss => by
    simp only [qeStepsM, Id.run_bind, List.foldl_cons, Kernel.blockStep, elimBlockM_id,
      Kernel.elimBlockAt_eq]
    exact qeStepsM_id budget _ ss
  | .residual qs' ψ r, (q, b, _, _) :: ss => by
    simp only [qeStepsM, List.foldl_cons, Kernel.blockStep]
    exact qeStepsM_id budget _ ss

/-- `Kernel.qeBlocks`, running `tick` before each candidate and test point, and
`note n j ψ` after each step of the block starting at `n` that eliminates
coordinate `j`, leaving `ψ`. The blocks run innermost first from a list of steps
(`Kernel.blockSteps`), at constant native stack in the compiled `Id` and `EIO`
specializations. -/
def qeBlocksM {m : Type → Type} [Monad m] (tick : m Unit) (note : Nat → Nat → Formula → m Unit)
    (n : Nat) (budget : Budget) (bs : List (Quantifier × Nat)) (plan : List (List Nat))
    (φ : Formula) : m Kernel.Outcome :=
  qeStepsM tick note budget (.success φ) (Kernel.blockSteps n bs plan [])

/-- At `Id` with trivial `tick` and `note`, `qeBlocksM` eliminates the blocks `bs` innermost
first with the same result formula or residual as `Kernel.qeBlocks`. -/
theorem qeBlocksM_id (n : Nat) (budget : Budget) (bs : List (Quantifier × Nat))
    (plan : List (List Nat)) (φ : Formula) :
    Id.run (qeBlocksM (pure ()) (fun _ _ _ => pure ()) n budget bs plan φ) =
      Kernel.qeBlocks n budget bs plan φ := by
  rw [qeBlocksM, qeStepsM_id, Kernel.qeBlocks_eq_qeBlocksImpl]
  rfl

/-- `Kernel.qeAux`, running `tick` before each candidate and test point, and
`note` after each step as in `qeBlocksM`. -/
def qeAuxM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (qs : List Quantifier)
    (φ : Formula) (budget : Budget) (plan : List (List Nat) := [])
    (note : Nat → Nat → Formula → m Unit := fun _ _ _ => pure ()) : m Kernel.Outcome :=
  qeBlocksM tick note n budget (Kernel.blocks qs) plan φ

/-- At `Id` with trivial `tick` and `note`, `qeAuxM` groups adjacent equal quantifiers of `qs`
into blocks and eliminates them innermost first, with the same result formula or residual as
`Kernel.qeAux`. -/
theorem qeAuxM_id (n : Nat) (qs : List Quantifier) (φ : Formula) (budget : Budget)
    (plan : List (List Nat)) :
    Id.run (qeAuxM (pure ()) n qs φ budget plan) = Kernel.qeAux n qs φ budget plan :=
  qeBlocksM_id ..

/-- `Kernel.qe`, running `tick` before each candidate and test point, and `note`
after each step as in `qeBlocksM`. -/
def qeM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (qs : List Quantifier)
    (φ : Formula) (budget : Budget := {}) (plan : List (List Nat) := [])
    (note : Nat → Nat → Formula → m Unit := fun _ _ _ => pure ()) : m Kernel.Outcome :=
  if φ.Valid (n + qs.length) then qeAuxM tick n qs φ budget plan note
  else pure (.residual qs φ .malformed)

/-- At `Id` with trivial `tick` and `note`, `qeM` gives the same outcome as `Kernel.qe`: a
`malformed` residual for a matrix not valid at arity `n + qs.length`, and otherwise the same
result of innermost-first elimination or the same residual. -/
theorem qeM_id (n : Nat) (qs : List Quantifier) (φ : Formula) (budget : Budget)
    (plan : List (List Nat)) :
    Id.run (qeM (pure ()) n qs φ budget plan) = Kernel.qe n qs φ budget plan := by
  unfold qeM Kernel.qe
  split
  · exact qeAuxM_id n qs φ budget plan
  · rfl

/-- `Kernel.nested`, running `tick` before each elimination step and test point. -/
def nestedM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (t : Kernel.Tree)
    (budget : Budget := {}) : m (ElimResult Formula) :=
  match t with
  | .body φ => pure (if φ.Valid n then .success φ else .declined .malformed)
  | .not t => do
    match ← nestedM tick n t budget with
    | .success ψ => pure (.success (mkNot ψ))
    | .declined r => pure (.declined r)
  | .and s t => do
    match ← nestedM tick n s budget with
    | .success ψ =>
      match ← nestedM tick n t budget with
      | .success χ => pure (.success (mkAnd ψ χ))
      | .declined r => pure (.declined r)
    | .declined r => pure (.declined r)
  | .or s t => do
    match ← nestedM tick n s budget with
    | .success ψ =>
      match ← nestedM tick n t budget with
      | .success χ => pure (.success (mkOr ψ χ))
      | .declined r => pure (.declined r)
    | .declined r => pure (.declined r)
  | .iff s t => do
    match ← nestedM tick n s budget with
    | .success ψ =>
      match ← nestedM tick n t budget with
      | .success χ => pure (.success (mkIff ψ χ))
      | .declined r => pure (.declined r)
    | .declined r => pure (.declined r)
  | .quant q t => do
    match ← nestedM tick (n + 1) t budget with
    | .success ψ => tick; elimQuantM tick q n ψ budget
    | .declined r => pure (.declined r)

/-- At `Id` with `tick := pure ()`, `nestedM` eliminates the quantifiers of `t` innermost first
with the same resulting formula or decline as `Kernel.nested`. -/
theorem nestedM_id (n : Nat) (t : Kernel.Tree) (budget : Budget) :
    Id.run (nestedM (pure ()) n t budget) = Kernel.nested n t budget := by
  induction t generalizing n with
  | body φ => rfl
  | not t ih =>
    simp only [nestedM, Kernel.nested, Id.run_bind, ih]
    split <;> rfl
  | and s t ihs iht | or s t ihs iht | iff s t ihs iht =>
    simp only [nestedM, Kernel.nested, Id.run_bind, ihs]
    split
    · simp only [Id.run_bind, iht]
      split <;> rfl
    · rfl
  | quant q t ih =>
    simp only [nestedM, Kernel.nested, Id.run_bind, ih]
    split
    · simp only [pure_bind, elimQuantM_id]
    · rfl

/-- `Kernel.nestedVal`, running `tick` as `nestedM` does. -/
def nestedValM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (t : Kernel.Tree)
    (budget : Budget := {}) : m (ElimResult (Formula × Bool)) :=
  match t with
  | .body φ => pure (if φ.Valid n then .success (φ, Kernel.evalClosed φ) else .declined .malformed)
  | .not t => do
    match ← nestedValM tick n t budget with
    | .success (ψ, v) => pure (.success (mkNot ψ, !v))
    | .declined r => pure (.declined r)
  | .and s t => do
    match ← nestedValM tick n s budget with
    | .success (ψ, v) =>
      match ← nestedValM tick n t budget with
      | .success (χ, w) => pure (.success (mkAnd ψ χ, v && w))
      | .declined r => pure (.declined r)
    | .declined r => pure (.declined r)
  | .or s t => do
    match ← nestedValM tick n s budget with
    | .success (ψ, v) =>
      match ← nestedValM tick n t budget with
      | .success (χ, w) => pure (.success (mkOr ψ χ, v || w))
      | .declined r => pure (.declined r)
    | .declined r => pure (.declined r)
  | .iff s t => do
    match ← nestedValM tick n s budget with
    | .success (ψ, v) =>
      match ← nestedValM tick n t budget with
      | .success (χ, w) =>
        pure (.success (mkIff ψ χ, v == w))
      | .declined r => pure (.declined r)
    | .declined r => pure (.declined r)
  | .quant q t => do
    match ← nestedValM tick (n + 1) t budget with
    | .success (ψ, _) => do
      tick
      let r ← elimQuantM tick q n ψ budget
      pure (Kernel.withVal r)
    | .declined r => pure (.declined r)

/-- `nestedValM` runs the same actions as `nestedM`, with the value of `evalClosed` on the
formula of its outcome. -/
theorem nestedValM_eq {m : Type → Type} [Monad m] [LawfulMonad m] (tick : m Unit) (n : Nat)
    (t : Kernel.Tree) (budget : Budget) :
    nestedValM tick n t budget = Kernel.withVal <$> nestedM tick n t budget := by
  induction t generalizing n with
  | body φ => simp only [nestedValM, nestedM, map_pure]; split <;> rfl
  | not t ih =>
    simp only [nestedValM, nestedM, ih, bind_map_left, map_bind]
    refine bind_congr (m := m) fun r => ?_
    cases r <;> simp [Kernel.withVal, Kernel.evalClosed_mkNot]
  | and s t ihs iht | or s t ihs iht | iff s t ihs iht =>
    simp only [nestedValM, nestedM, ihs, iht, bind_map_left, map_bind]
    refine bind_congr fun r => ?_
    cases r with
    | declined r => simp [Kernel.withVal]
    | success ψ =>
      simp only [Kernel.withVal, map_bind]
      refine bind_congr fun r' => ?_
      cases r' <;>
        simp [Kernel.withVal, Kernel.evalClosed_mkAnd,
          Kernel.evalClosed_mkOr, Kernel.evalClosed_mkIff]
  | quant q t ih =>
    simp only [nestedValM, nestedM, ih, bind_map_left, map_bind]
    refine bind_congr fun r => ?_
    cases r with
    | declined r => simp [Kernel.withVal]
    | success ψ =>
      simp only [map_eq_pure_bind, bind_assoc]
      rfl

/-- At `Id` with `tick := pure ()`, `nestedValM` and `Kernel.nestedVal` both return the same
quantifier-free formula and its Boolean value with every free coordinate set to `1`, or the same
decline. -/
theorem nestedValM_id (n : Nat) (t : Kernel.Tree) (budget : Budget) :
    Id.run (nestedValM (pure ()) n t budget) = Kernel.nestedVal n t budget := by
  rw [nestedValM_eq, Kernel.nestedVal_eq, ← nestedM_id]
  rfl

/-- Pending work of `nestedLoop` and `nestedValLoop`: a subtree to eliminate with `n` free
coordinates, or a connective or quantifier to apply to the results on top of the result list. -/
inductive NestTask where
  | visit (n : Nat) (t : Kernel.Tree)
  | not
  | and
  | or
  | iff
  | quant (q : Quantifier) (n : Nat)

/-- A bound on the steps `nestedLoop` takes for one pending item. -/
noncomputable def NestTask.cost : NestTask → Nat
  | .visit _ t => 2 * sizeOf t
  | _ => 1

/-- `nestedM` run over the pending work `todo` onto the results `rs` (`nestedLoop_visit`).
The pending subtrees and connectives are held on lists; compiled at `Id` and `EIO`, where
each step's continuation is a tail call, it runs at constant native stack. -/
@[specialize] def nestedLoop {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget) :
    List NestTask → List Formula → m (ElimResult Formula)
  | [], ψ :: _ => pure (.success ψ)
  | .visit n (.body φ) :: todo, rs =>
    if φ.Valid n then nestedLoop tick budget todo (φ :: rs) else pure (.declined .malformed)
  | .visit n (.not t) :: todo, rs => nestedLoop tick budget (.visit n t :: .not :: todo) rs
  | .visit n (.and s t) :: todo, rs =>
    nestedLoop tick budget (.visit n s :: .visit n t :: .and :: todo) rs
  | .visit n (.or s t) :: todo, rs =>
    nestedLoop tick budget (.visit n s :: .visit n t :: .or :: todo) rs
  | .visit n (.iff s t) :: todo, rs =>
    nestedLoop tick budget (.visit n s :: .visit n t :: .iff :: todo) rs
  | .visit n (.quant q t) :: todo, rs =>
    nestedLoop tick budget (.visit (n + 1) t :: .quant q n :: todo) rs
  | .not :: todo, ψ :: rs => nestedLoop tick budget todo (mkNot ψ :: rs)
  | .and :: todo, χ :: ψ :: rs => nestedLoop tick budget todo (mkAnd ψ χ :: rs)
  | .or :: todo, χ :: ψ :: rs => nestedLoop tick budget todo (mkOr ψ χ :: rs)
  | .iff :: todo, χ :: ψ :: rs =>
    nestedLoop tick budget todo (mkIff ψ χ :: rs)
  | .quant q n :: todo, ψ :: rs => do
    tick
    match ← elimQuantM tick q n ψ budget with
    | .success χ => nestedLoop tick budget todo (χ :: rs)
    | .declined r => pure (.declined r)
  | _, _ => pure (.declined .malformed)
termination_by todo => (todo.map NestTask.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals simp [NestTask.cost]
  all_goals omega

/-- In `nestedLoop`, visiting `.visit n t` runs the nested computation on `t` at arity `n`, pushes
its successful result and continues with the pending work, or returns its decline unchanged. -/
theorem nestedLoop_visit {m : Type → Type} [Monad m] [LawfulMonad m] (tick : m Unit)
    (budget : Budget) (t : Kernel.Tree) :
    ∀ (n : Nat) (todo : List NestTask) (rs : List Formula),
      nestedLoop tick budget (.visit n t :: todo) rs = (do
        match ← nestedM tick n t budget with
        | .success ψ => nestedLoop tick budget todo (ψ :: rs)
        | .declined r => pure (.declined r)) := by
  induction t with
  | body φ =>
    intro n todo rs
    simp only [nestedLoop, nestedM, pure_bind]
    split <;> rfl
  | not t ih =>
    intro n todo rs
    simp only [nestedLoop, ih, nestedM, bind_assoc]
    refine bind_congr fun r => ?_
    cases r <;> simp
  | and s t ihs iht | or s t ihs iht | iff s t ihs iht =>
    intro n todo rs
    simp only [nestedLoop, ihs, nestedM, bind_assoc]
    refine bind_congr fun r => ?_
    cases r with
    | declined r => simp
    | success ψ =>
      simp only [iht, bind_assoc]
      refine bind_congr fun r' => ?_
      cases r' <;> simp [nestedLoop]
  | quant q t ih =>
    intro n todo rs
    simp only [nestedLoop, ih, nestedM, bind_assoc]
    refine bind_congr fun r => ?_
    cases r <;> simp

/-- Started on the single pending item `.visit n t` with no results, `nestedLoop` returns the
formula obtained by eliminating the quantifiers of `t` innermost first, or the decline, as
`nestedM` does. -/
theorem nestedLoop_eq {m : Type → Type} [Monad m] [LawfulMonad m] (tick : m Unit) (n : Nat)
    (t : Kernel.Tree) (budget : Budget) :
    nestedLoop tick budget [.visit n t] [] = nestedM tick n t budget := by
  rw [nestedLoop_visit]
  conv => rhs; rw [← bind_pure (nestedM tick n t budget)]
  refine bind_congr fun r => ?_
  cases r <;> simp [nestedLoop]

/-- `nestedValM` run over the pending work `todo` onto the results `rs` (`nestedValLoop_visit`).
The pending subtrees and connectives are held on lists; compiled at `Id` and `EIO`, where
each step's continuation is a tail call, it runs at constant native stack. -/
@[specialize] def nestedValLoop {m : Type → Type} [Monad m] (tick : m Unit) (budget : Budget) :
    List NestTask → List (Formula × Bool) → m (ElimResult (Formula × Bool))
  | [], r :: _ => pure (.success r)
  | .visit n (.body φ) :: todo, rs =>
    if φ.Valid n then nestedValLoop tick budget todo ((φ, Kernel.evalClosed φ) :: rs)
    else pure (.declined .malformed)
  | .visit n (.not t) :: todo, rs => nestedValLoop tick budget (.visit n t :: .not :: todo) rs
  | .visit n (.and s t) :: todo, rs =>
    nestedValLoop tick budget (.visit n s :: .visit n t :: .and :: todo) rs
  | .visit n (.or s t) :: todo, rs =>
    nestedValLoop tick budget (.visit n s :: .visit n t :: .or :: todo) rs
  | .visit n (.iff s t) :: todo, rs =>
    nestedValLoop tick budget (.visit n s :: .visit n t :: .iff :: todo) rs
  | .visit n (.quant q t) :: todo, rs =>
    nestedValLoop tick budget (.visit (n + 1) t :: .quant q n :: todo) rs
  | .not :: todo, (ψ, v) :: rs => nestedValLoop tick budget todo ((mkNot ψ, !v) :: rs)
  | .and :: todo, (χ, w) :: (ψ, v) :: rs =>
    nestedValLoop tick budget todo ((mkAnd ψ χ, v && w) :: rs)
  | .or :: todo, (χ, w) :: (ψ, v) :: rs =>
    nestedValLoop tick budget todo ((mkOr ψ χ, v || w) :: rs)
  | .iff :: todo, (χ, w) :: (ψ, v) :: rs =>
    nestedValLoop tick budget todo
      ((mkIff ψ χ, v == w) :: rs)
  | .quant q n :: todo, (ψ, _) :: rs => do
    tick
    let r ← elimQuantM tick q n ψ budget
    match Kernel.withVal r with
    | .success χ => nestedValLoop tick budget todo (χ :: rs)
    | .declined r => pure (.declined r)
  | _, _ => pure (.declined .malformed)
termination_by todo => (todo.map NestTask.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals simp [NestTask.cost]
  all_goals omega

/-- In `nestedValLoop`, visiting `.visit n t` runs the nested computation on `t` at arity `n`,
pushes its successful formula and Boolean value and continues with the pending work, or returns
its decline unchanged. -/
theorem nestedValLoop_visit {m : Type → Type} [Monad m] [LawfulMonad m] (tick : m Unit)
    (budget : Budget) (t : Kernel.Tree) :
    ∀ (n : Nat) (todo : List NestTask) (rs : List (Formula × Bool)),
      nestedValLoop tick budget (.visit n t :: todo) rs = (do
        match ← nestedValM tick n t budget with
        | .success r => nestedValLoop tick budget todo (r :: rs)
        | .declined r => pure (.declined r)) := by
  induction t with
  | body φ =>
    intro n todo rs
    simp only [nestedValLoop, nestedValM, pure_bind]
    split <;> rfl
  | not t ih =>
    intro n todo rs
    simp only [nestedValLoop, ih, nestedValM, bind_assoc]
    refine bind_congr fun r => ?_
    rcases r with ⟨ψ, v⟩ | r <;> simp [nestedValLoop]
  | and s t ihs iht | or s t ihs iht | iff s t ihs iht =>
    intro n todo rs
    simp only [nestedValLoop, ihs, nestedValM, bind_assoc]
    refine bind_congr fun r => ?_
    rcases r with ⟨ψ, v⟩ | r
    · simp only [iht, bind_assoc]
      refine bind_congr fun r' => ?_
      rcases r' with ⟨χ, w⟩ | r' <;> simp [nestedValLoop]
    · simp
  | quant q t ih =>
    intro n todo rs
    simp only [nestedValLoop, ih, nestedValM, bind_assoc]
    refine bind_congr fun r => ?_
    rcases r with ⟨ψ, v⟩ | r <;> simp [nestedValLoop]

/-- Started on `.visit n t` with no results, `nestedValLoop` and `nestedValM` return the same
formula from innermost-first elimination and its Boolean value with every free coordinate set to
`1`, or the same decline. -/
theorem nestedValLoop_eq {m : Type → Type} [Monad m] [LawfulMonad m] (tick : m Unit) (n : Nat)
    (t : Kernel.Tree) (budget : Budget) :
    nestedValLoop tick budget [.visit n t] [] = nestedValM tick n t budget := by
  rw [nestedValLoop_visit]
  conv => rhs; rw [← bind_pure (nestedValM tick n t budget)]
  refine bind_congr fun r => ?_
  cases r <;> simp [nestedValLoop]

/-- `Kernel.nested`, recursing natively to depth `k` and eliminating the subtrees below it
with `nestedLoop` (`nestedCut_eq`). -/
def nestedCut (budget : Budget) (k : UInt8) (n : Nat) (t : @& Kernel.Tree) : ElimResult Formula :=
  if k = 0 then Id.run (nestedLoop (pure ()) budget [.visit n t] []) else
  match t with
  | .body φ => if φ.Valid n then .success φ else .declined .malformed
  | .not t =>
    match nestedCut budget (k - 1) n t with
    | .success ψ => .success (mkNot ψ)
    | .declined r => .declined r
  | .and s t =>
    match nestedCut budget (k - 1) n s with
    | .success ψ =>
      match nestedCut budget (k - 1) n t with
      | .success χ => .success (mkAnd ψ χ)
      | .declined r => .declined r
    | .declined r => .declined r
  | .or s t =>
    match nestedCut budget (k - 1) n s with
    | .success ψ =>
      match nestedCut budget (k - 1) n t with
      | .success χ => .success (mkOr ψ χ)
      | .declined r => .declined r
    | .declined r => .declined r
  | .iff s t =>
    match nestedCut budget (k - 1) n s with
    | .success ψ =>
      match nestedCut budget (k - 1) n t with
      | .success χ => .success (mkIff ψ χ)
      | .declined r => .declined r
    | .declined r => .declined r
  | .quant q t =>
    match nestedCut budget (k - 1) (n + 1) t with
    | .success ψ => Kernel.elimQuant q n ψ budget
    | .declined r => .declined r
termination_by structural t

/-- For every cutoff `k`, `nestedCut budget k n t` returns the same formula from eliminating the
quantifiers of `t` innermost first, or the same decline, as `Kernel.nested n t budget`. -/
theorem nestedCut_eq (budget : Budget) (t : Kernel.Tree) :
    ∀ (k : UInt8) (n : Nat), nestedCut budget k n t = Kernel.nested n t budget := by
  induction t with
  | body φ => intro k n; unfold nestedCut; split
              · rw [nestedLoop_eq, nestedM_id]
              · rfl
  | not t ih =>
    intro k n; unfold nestedCut; split
    · rw [nestedLoop_eq, nestedM_id]
    · simp only [ih, Kernel.nested]
  | and s t ihs iht | or s t ihs iht | iff s t ihs iht =>
    intro k n; unfold nestedCut; split
    · rw [nestedLoop_eq, nestedM_id]
    · simp only [ihs, iht, Kernel.nested]
  | quant q t ih =>
    intro k n; unfold nestedCut; split
    · rw [nestedLoop_eq, nestedM_id]
    · simp only [ih, Kernel.nested]

/-- `Kernel.nested` at bounded native stack (`Kernel.nested_eq_nestedImpl`). -/
@[inline] def nestedImpl (n : Nat) (t : Kernel.Tree) (budget : Budget := {}) :
    ElimResult Formula :=
  nestedCut budget 64 n t

/-- Both eliminate the tree's quantifiers innermost first and return the same quantifier-free
formula, or the same decline from validation or elimination. `nestedImpl` bounds the native stack
used for the tree traversal. -/
@[csimp] theorem Kernel.nested_eq_nestedImpl : @Kernel.nested = @nestedImpl := by
  funext n t budget
  exact (nestedCut_eq budget t 64 n).symm

/-- `Kernel.nestedVal`, recursing natively to depth `k` and eliminating the subtrees below it
with `nestedValLoop` (`nestedValCut_eq`). -/
def nestedValCut (budget : Budget) (k : UInt8) (n : Nat) (t : @& Kernel.Tree) :
    ElimResult (Formula × Bool) :=
  if k = 0 then Id.run (nestedValLoop (pure ()) budget [.visit n t] []) else
  match t with
  | .body φ => if φ.Valid n then .success (φ, Kernel.evalClosed φ) else .declined .malformed
  | .not t =>
    match nestedValCut budget (k - 1) n t with
    | .success (ψ, v) => .success (mkNot ψ, !v)
    | .declined r => .declined r
  | .and s t =>
    match nestedValCut budget (k - 1) n s with
    | .success (ψ, v) =>
      match nestedValCut budget (k - 1) n t with
      | .success (χ, w) => .success (mkAnd ψ χ, v && w)
      | .declined r => .declined r
    | .declined r => .declined r
  | .or s t =>
    match nestedValCut budget (k - 1) n s with
    | .success (ψ, v) =>
      match nestedValCut budget (k - 1) n t with
      | .success (χ, w) => .success (mkOr ψ χ, v || w)
      | .declined r => .declined r
    | .declined r => .declined r
  | .iff s t =>
    match nestedValCut budget (k - 1) n s with
    | .success (ψ, v) =>
      match nestedValCut budget (k - 1) n t with
      | .success (χ, w) =>
        .success (mkIff ψ χ, v == w)
      | .declined r => .declined r
    | .declined r => .declined r
  | .quant q t =>
    match nestedValCut budget (k - 1) (n + 1) t with
    | .success (ψ, _) => Kernel.withVal (Kernel.elimQuant q n ψ budget)
    | .declined r => .declined r
termination_by structural t

/-- For every cutoff `k`, `nestedValCut budget k n t` and `Kernel.nestedVal n t budget` both
return the same quantifier-free formula and its Boolean value with every free coordinate set to
`1`, or the same decline. -/
theorem nestedValCut_eq (budget : Budget) (t : Kernel.Tree) :
    ∀ (k : UInt8) (n : Nat), nestedValCut budget k n t = Kernel.nestedVal n t budget := by
  induction t with
  | body φ => intro k n; unfold nestedValCut; split
              · rw [nestedValLoop_eq, nestedValM_id]
              · rfl
  | not t ih =>
    intro k n; unfold nestedValCut; split
    · rw [nestedValLoop_eq, nestedValM_id]
    · simp only [ih, Kernel.nestedVal]
  | and s t ihs iht | or s t ihs iht | iff s t ihs iht =>
    intro k n; unfold nestedValCut; split
    · rw [nestedValLoop_eq, nestedValM_id]
    · simp only [ihs, iht, Kernel.nestedVal]
  | quant q t ih =>
    intro k n; unfold nestedValCut; split
    · rw [nestedValLoop_eq, nestedValM_id]
    · simp only [ih, Kernel.nestedVal]

/-- `Kernel.nestedVal` at bounded native stack (`Kernel.nestedVal_eq_nestedValImpl`). -/
@[inline] def nestedValImpl (n : Nat) (t : Kernel.Tree) (budget : Budget := {}) :
    ElimResult (Formula × Bool) :=
  nestedValCut budget 64 n t

/-- `nestedValImpl` and `Kernel.nestedVal` both return the same quantifier-free formula and its
Boolean value with every free coordinate set to `1`, or the same decline. `nestedValImpl` bounds
the native stack used to traverse the quantifier tree. -/
@[csimp] theorem Kernel.nestedVal_eq_nestedValImpl : @Kernel.nestedVal = @nestedValImpl := by
  funext n t budget
  exact (nestedValCut_eq budget t 64 n).symm

/-- `decideTree` by `nestedVal`. -/
def Kernel.decideTreeImpl (t : Kernel.Tree) (budget : Budget := {}) : Option Bool :=
  match Kernel.nestedVal 0 t budget with
  | .success (_, v) => some v
  | .declined _ => none

/-- Both evaluate the result of nested elimination at free arity zero and return `none` if
validation or elimination declines. -/
@[csimp] theorem Kernel.decideTree_eq_decideTreeImpl :
    @Kernel.decideTree = @Kernel.decideTreeImpl := by
  funext t budget
  rw [Kernel.decideTree, Kernel.decideTreeImpl, Kernel.nestedVal_eq]
  cases Kernel.nested 0 t budget <;> rfl

/-- Eliminate `∃ x` from `φ : QF (n+1)`, `x` being the last coordinate. -/
def elim (φ : QF (n + 1)) (budget : Budget := {}) : ElimResult (QF n) :=
  match Kernel.elim n φ.kernelBody budget with
  | .success ψ =>
    match ψ.decode n with
    | some χ => .success χ
    | none => .declined .malformed
  | .declined r => .declined r

/-- Split a prenex formula into its prefix and list-form matrix. -/
def kernelParts : Prenex n → List Quantifier × Formula
  | .matrix p => ([], p.kernelBody)
  | .quant q p => let (qs, φ) := kernelParts p; (q :: qs, φ)

/-- `kernelParts`, with the quantifiers above collected in reverse in `acc`. -/
def kernelPartsOnto : Prenex n → List Quantifier → List Quantifier × Formula
  | .matrix p, acc => (acc.reverse, p.kernelBody)
  | .quant q p, acc => kernelPartsOnto p (q :: acc)

/-- `kernelPartsOnto p acc` is `kernelParts p` with the reverse of `acc` prepended to its
prefix. -/
theorem kernelPartsOnto_eq : ∀ (p : Prenex n) (acc : List Quantifier),
    kernelPartsOnto p acc = (acc.reverse ++ (kernelParts p).1, (kernelParts p).2)
  | .matrix _, _ => by simp [kernelPartsOnto, kernelParts]
  | .quant q p, acc => by simp [kernelPartsOnto, kernelParts, kernelPartsOnto_eq p]

/-- Return the quantifier prefix in outermost-first order and the matrix in list form,
traversing the prefix at constant native stack. -/
def kernelPartsImpl (p : Prenex n) : List Quantifier × Formula := kernelPartsOnto p []

/-- Both functions return the outermost-first quantifier prefix and the matrix in list form.
`kernelPartsImpl` uses constant native stack to traverse the prefix. -/
@[csimp] theorem kernelParts_eq_kernelPartsImpl : @kernelParts = @kernelPartsImpl := by
  funext n p
  simp [kernelPartsImpl, kernelPartsOnto_eq]

/-- Outcome of public quantifier elimination. -/
inductive QeOutcome (n : Nat) where
  /-- Every quantifier was eliminated, with the quantifier-free result `ψ`. -/
  | success (ψ : QF n)
  /-- Elimination stopped for `reason`, leaving the prenex formula `p`. -/
  | residual (p : Prenex n) (reason : Reason)

/-- Eliminate one quantifier from `QF (n+1)`; `∀` is eliminated as `¬ ∃ ¬`, and
the negated output must fit the node and term budgets. -/
def elimQuant (q : Quantifier) (φ : QF (n + 1)) (budget : Budget := {}) : ElimResult (QF n) :=
  match q with
  | .existsReal => elim φ budget
  | .forallReal =>
    match elim (.not φ) budget with
    | .success ψ =>
      match Kernel.checkSize budget (.not ψ.kernelBody) with
      | .success _ => .success (.not ψ)
      | .declined r => .declined r
    | .declined r => .declined r

/-- Quantifier elimination on a prenex formula, innermost quantifier first.
A stalled step returns the remaining prefix over the partially eliminated
matrix; it is the original input when no step succeeded. -/
def qe : Prenex n → Budget → QeOutcome n
  | .matrix φ, _ => .success φ
  | .quant q p, budget =>
    match qe p budget with
    | .success ψ =>
      match elimQuant q ψ budget with
      | .success χ => .success χ
      | .declined r => .residual (.quant q (.matrix ψ)) r
    | .residual p' r => .residual (.quant q p') r

/-- The quantifiers passed on the way from arity `n` down to the matrix at arity `m`, innermost
last. -/
inductive Binders (n : Nat) : Nat → Type where
  | nil : Binders n n
  | push (bs : Binders n m) (q : Quantifier) : Binders n (m + 1)

/-- Finish `qe` from the outcome `r` below the binders `bs`, innermost first. -/
def qeUp (budget : Budget) : Binders n m → QeOutcome m → QeOutcome n
  | .nil, r => r
  | .push bs q, .success ψ =>
    match elimQuant q ψ budget with
    | .success χ => qeUp budget bs (.success χ)
    | .declined r => qeUp budget bs (.residual (.quant q (.matrix ψ)) r)
  | .push bs q, .residual p' r => qeUp budget bs (.residual (.quant q p') r)

/-- Descend to the matrix of `p` below the binders `bs`, then finish with `qeUp`. -/
def qeDown (budget : Budget) : Binders n m → Prenex m → QeOutcome n
  | bs, .matrix φ => qeUp budget bs (.success φ)
  | bs, .quant q p => qeDown budget (.push bs q) p

/-- `qeDown budget bs p` eliminates the quantifiers of `p` and then the binders in `bs`, innermost
first. Around a residual it rebuilds the remaining outer binders. -/
theorem qeDown_eq (budget : Budget) :
    ∀ {m : Nat} (bs : Binders n m) (p : Prenex m), qeDown budget bs p = qeUp budget bs (qe p budget)
  | _, bs, .matrix φ => rfl
  | _, bs, .quant q p => by
    rw [qeDown, qeDown_eq budget _ p, qe]
    cases qe p budget with
    | success ψ =>
      simp only [qeUp]
      cases elimQuant q ψ budget <;> rfl
    | residual p' r => rfl

/-- `qe` at constant native stack (`qe_eq_qeImpl`). -/
def qeImpl (p : Prenex n) (budget : Budget) : QeOutcome n := qeDown budget .nil p

/-- `qeImpl` eliminates the quantifiers of a prenex formula innermost first with the same
quantifier-free result, or the same residual prenex formula and reason, as `qe`. -/
@[csimp] theorem qe_eq_qeImpl : @qe = @qeImpl := by
  funext n p budget
  rw [qeImpl, qeDown_eq]
  rfl

/-- A coordinate has degree zero in `p` exactly when it has degree zero in each of `p`'s atom
polynomials. -/
theorem degree_eq_zero {n : Nat} (i : Fin n) :
    ∀ p : QF n, p.degree i = 0 ↔ ∀ q ∈ p.polys, q.degreeOf i = 0
  | .atom a => by simp [QF.degree]
  | .tt | .ff => by simp [QF.degree, QF.polys, QF.polys.go]
  | .not p => by simpa [QF.degree] using degree_eq_zero i p
  | .and p q | .or p q | .iff p q => by
    simp only [QF.degree, Nat.max_eq_zero_iff, degree_eq_zero i p, degree_eq_zero i q,
      QF.polys_and, QF.polys_or, QF.polys_iff, List.mem_append]
    exact ⟨fun ⟨h1, h2⟩ r hr => hr.elim (h1 r) (h2 r), fun h => ⟨fun r hr => h r (.inl hr),
      fun r hr => h r (.inr hr)⟩⟩

/-- A polynomial without terms has degree zero in every coordinate. -/
theorem degreeOf_of_isEmpty {n : Nat} (i : Fin n) (q : Poly n) (h : q.terms.isEmpty) :
    q.degreeOf i = 0 := by
  rw [MvPoly.degreeOf_eq, MvPoly.foldTerms_eq_foldl_termsList, MvPoly.termsList,
    Array.isEmpty_iff.mp h]
  rfl

/-- Whether the coordinates `0, …, n` all have degree zero in `p`, leaving only the last
(`paramsFree_iff`). It collects the atom polynomials that have terms once and, unless there are
none, queries the degree of each of the `n + 1` parameters on that list: `O(N + (n + 1)·T)` for
`N` nodes and `T` terms, linear in the dense input, against `Θ((n + 1)·N)` worst-case syntax
traversal for one `QF.degree` walk per parameter. It lives here, in a precompiled library. -/
def paramsFree {n : Nat} (p : QF (n + 2)) : Bool :=
  let ps := p.polys.filter fun q => !q.terms.isEmpty
  ps.isEmpty || (List.finRange (n + 1)).all fun i => ps.all fun q => q.degreeOf i.castSucc == 0

/-- `paramsFree p` holds exactly when each of the coordinates `0, …, n` has degree zero in
`p`. -/
theorem paramsFree_iff {n : Nat} (p : QF (n + 2)) :
    paramsFree p = (List.finRange (n + 1)).all fun i => p.degree i.castSucc == 0 := by
  have key : ∀ ps : List (Poly (n + 2)), (ps.isEmpty || (List.finRange (n + 1)).all fun i =>
      ps.all fun q => q.degreeOf i.castSucc == 0) =
      (List.finRange (n + 1)).all fun i => ps.all fun q => q.degreeOf i.castSucc == 0 := by
    intro ps; cases ps <;> simp
  rw [paramsFree, key]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, beq_iff_eq, List.mem_filter, Bool.not_eq_true',
    degree_eq_zero, and_imp]
  refine ⟨fun h i hi q hq => ?_, fun h i hi q hq _ => h i hi q hq⟩
  by_cases he : q.terms.isEmpty
  · exact degreeOf_of_isEmpty _ q he
  · exact h i hi q hq (by simpa using he)

end Hex.VirtualSubst
