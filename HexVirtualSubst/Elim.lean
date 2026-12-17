/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Substitution
public import HexVirtualSubst.Order
public import HexVirtualSubst.Simplify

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
  /-- Test points of one elimination, checked before any substitution. -/
  maxSteps : Nat := 100000
  /-- Nodes of the formula produced by one elimination. -/
  maxNodes : Nat := 1000000
  /-- Polynomial terms over all atom occurrences of the formula produced by one
  elimination. -/
  maxTerms : Nat := 1000000
  /-- Whether a prefix block of like quantifiers is eliminated in the order
  `Order.order` rather than innermost first. -/
  reorder : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Stable decline reasons. Only the first group is produced by the core
eliminator; the rest are reported by the tactic frontend. -/
inductive Reason where
  | degreeExceeded (coordinate degree bound : Nat)
  | malformed
  | stepBudget
  | nodeBudget
  | termBudget
  /-- No binder of a block is estimated to fit the node and term budgets (`feasible`). -/
  | sizeEstimate
  | nonPolynomial
  | unsupportedBinder
  | symbolicDenominator
  | symbolicResidue
  | replayBudget
  | certificateRejected
  | backendUnavailable
  deriving DecidableEq, Repr, Inhabited

/-- Outcome of one elimination step. -/
inductive ElimResult (α : Type) where
  | success (ψ : α)
  | declined (reason : Reason)
  deriving DecidableEq, Repr

/-- A decline reason for coordinate `j`, the coordinate eliminated in its place. -/
def Reason.rename (j : Nat) : Reason → Reason
  | .degreeExceeded _ d b => .degreeExceeded j d b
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

/-- A formula whose atoms carry a slot: equal polynomials share one. -/
inductive Slotted where
  | atom (p : ListPoly) (i : Nat) (c : Cmp)
  | tt
  | ff
  | not (φ : Slotted)
  | and (φ ψ : Slotted)
  | or (φ ψ : Slotted)

/-- The formula without its slots. -/
def Slotted.erase : Slotted → Formula
  | .atom p _ c => .atom p c
  | .tt => .tt
  | .ff => .ff
  | .not φ => .not φ.erase
  | .and φ ψ => .and φ.erase ψ.erase
  | .or φ ψ => .or φ.erase ψ.erase

/-- Tag the atoms of `φ`, `m` holding the slots given so far. -/
def slotted : Formula → Std.HashMap ListPoly Nat → Slotted × Std.HashMap ListPoly Nat
  | .atom p c, m =>
    match m[p]? with
    | some i => (.atom p i c, m)
    | none => (.atom p m.size c, m.insert p m.size)
  | .tt, m => (.tt, m)
  | .ff, m => (.ff, m)
  | .not φ, m => let (φ, m) := slotted φ m; (.not φ, m)
  | .and φ ψ, m => let (φ, m) := slotted φ m; let (ψ, m) := slotted ψ m; (.and φ ψ, m)
  | .or φ ψ, m => let (φ, m) := slotted φ m; let (ψ, m) := slotted ψ m; (.or φ ψ, m)

theorem erase_slotted : ∀ (φ : Formula) (m : Std.HashMap ListPoly Nat),
    (slotted φ m).1.erase = φ
  | .atom p c, m => by simp only [slotted]; split <;> rfl
  | .tt, _ | .ff, _ => rfl
  | .not φ, m => by simp only [slotted, Slotted.erase, erase_slotted φ m]
  | .and φ ψ, m | .or φ ψ, m => by
    simp only [slotted, Slotted.erase, erase_slotted φ m, erase_slotted ψ _]

/-- The products of a root's coordinates that `Root.value` multiplies by the
coefficients: `u² + v²·d`, `u·w`, `w²`, `u·v` and `v·w`. -/
structure _root_.Hex.VirtualSubst.Root.Prods where
  sq : ListPoly
  uw : ListPoly
  ww : ListPoly
  uv : ListPoly
  vw : ListPoly
  deriving Inhabited

open ListPoly in
/-- The products of `r` (`Root.Prods`). -/
def _root_.Hex.VirtualSubst.Root.prods (r : Root) : Root.Prods :=
  ⟨add (mul r.u r.u) (mul (mul r.v r.v) r.d), mul r.u r.w, mul r.w r.w, mul r.u r.v, mul r.v r.w⟩

open ListPoly in
/-- `Root.value` from the products `P = r.prods`. -/
def _root_.Hex.VirtualSubst.Root.valueBy (P : Root.Prods) (q : ListPoly.Quadratic) :
    ListPoly × ListPoly :=
  (add (add (mul q.a P.sq) (mul q.b P.uw)) (mul q.c P.ww),
    add (smul 2 (mul q.a P.uv)) (mul q.b P.vw))

/-- `Root.sign` from the products `P.get = r.prods`, forced only for a
nonconstant `q`. -/
def _root_.Hex.VirtualSubst.Root.signBy (r : Root) (P : Thunk Root.Prods)
    (q : ListPoly.Quadratic) : Sign :=
  if q.a.isEmpty && q.b.isEmpty then Sign.ofPoly q.c else
  let (U, V) := Root.valueBy P.get q
  radicalSign U V r.d

theorem _root_.Hex.VirtualSubst.Root.signBy_eq (r : Root) (P : Thunk Root.Prods)
    (q : ListPoly.Quadratic) (h : P.get = r.prods) : r.signBy P q = r.sign q := by
  unfold Root.signBy; rw [h]; rfl

open ListPoly in
/-- `Root.epsSign` from the products `P.get = r.prods` and the sign `s0 = r.sign q`. -/
def _root_.Hex.VirtualSubst.Root.epsBy (r : Root) (P : Thunk Root.Prods) (s0 : Sign)
    (q : ListPoly.Quadratic) : Sign :=
  let s1 := r.signBy P ⟨[], smul 2 q.a, q.b⟩
  let s2 := Sign.ofPoly q.a
  ⟨mkAnd s0.zero (mkAnd s1.zero s2.zero),
    mkOr s0.pos (mkOr (mkAnd s0.zero s1.pos) (mkAnd s0.zero (mkAnd s1.zero s2.pos))),
    mkOr s0.neg (mkOr (mkAnd s0.zero s1.neg) (mkAnd s0.zero (mkAnd s1.zero s2.neg)))⟩

theorem _root_.Hex.VirtualSubst.Root.epsBy_eq (r : Root) (P : Thunk Root.Prods)
    (q : ListPoly.Quadratic) (h : P.get = r.prods) : r.epsBy P (r.sign q) q = r.epsSign q := by
  simp only [Root.epsBy, Root.signBy_eq r P _ h]; rfl

/-- What a test point shares with its substitution: the products of its root,
computed on first use, and the signs at the root itself, which the interval to
its right reads for `q(r)`. -/
abbrev Shared := Thunk Root.Prods × Array (Option (ListPoly × Sign))

/-- The shared data is right for the point `t`. -/
def SharedGood (n : Nat) (t : Point) (c : Shared) : Prop :=
  match t with
  | .negInf => True
  | .root r => c.1.get = r.prods
  | .eps r => c.1.get = r.prods ∧
    ∀ (i : Nat) p s, c.2[i]? = some (some (p, s)) → s = r.sign (r.reduce (ListPoly.quadratic n p))

/-- `r.sign q` for the polynomial `p` at slot `i`, read from the signs `c.2` at
the root itself when they hold `p`. -/
def rootSign (r : Root) (c : Shared) (p : ListPoly) (i : Nat) (q : ListPoly.Quadratic) : Sign :=
  match c.2[i]? with
  | some (some (p', s)) => if p' == p then s else r.signBy c.1 q
  | _ => r.signBy c.1 q

theorem rootSign_eq (n : Nat) (r : Root) (c : Shared) (p : ListPoly) (i : Nat)
    (h : SharedGood n (.eps r) c) :
    rootSign r c p i (r.reduce (ListPoly.quadratic n p)) =
      r.sign (r.reduce (ListPoly.quadratic n p)) := by
  obtain ⟨h1, h2⟩ := h
  unfold rootSign
  rw [Root.signBy_eq r c.1 _ h1]
  split
  · rename_i p₀ s₀ hc
    split
    · rename_i he
      have : p₀ = p := by simpa using he
      subst this
      exact h2 i p₀ s₀ hc
    · rfl
  · rfl

/-- `Point.sign n t p` from the coefficients `q = ListPoly.quadratic n p`, the
shared data `c` and the slot `i` of `p` (`signWith_eq`). -/
def signWith (t : Point) (c : Shared) (p : ListPoly) (i : Nat) (q : ListPoly.Quadratic) : Sign :=
  match t with
  | .negInf => negInfSign q
  | .root r => r.signBy c.1 (r.reduce q)
  | .eps r =>
    let q := r.reduce q
    let s := r.epsBy c.1 (rootSign r c p i q) q
    if p = r.src then { s with zero := .ff } else s

theorem signWith_eq (n : Nat) (t : Point) (c : Shared) (p : ListPoly) (i : Nat)
    (h : SharedGood n t c) : signWith t c p i (ListPoly.quadratic n p) = t.sign n p := by
  cases t with
  | negInf => rfl
  | root r => simp only [SharedGood] at h; simp only [signWith, Root.signBy_eq r c.1 _ h]; rfl
  | eps r =>
    simp only [signWith, rootSign_eq n r c p i h, Root.epsBy_eq r c.1 _ h.1]
    rfl

/-- Fresh shared data for the root `r`. -/
def Shared.fresh (r : Root) : Shared := (Thunk.mk fun _ => r.prods, #[])

/-- The shared data for the point `t`, taken over from the previous point when
that was the root which `t` lies just to the right of, else fresh. -/
def Shared.start (last : Option (Root × Shared)) : Point → Shared
  | .negInf => (.pure default, #[])
  | .root r => Shared.fresh r
  | .eps r =>
    match last with
    | some (r', c) => if withPtrEq r r' (fun _ => r == r') (by intro h; simp [h]) then c
      else Shared.fresh r
    | none => Shared.fresh r

/-- What the point `t`, with shared data `c` and final signs `ss`, passes to the next. -/
def Shared.next (t : Point) (c : Shared) (ss : Array (Option (ListPoly × Sign))) :
    Option (Root × Shared) :=
  match t with
  | .root r => some (r, (c.1, ss))
  | _ => none

/-- The data passed on is that of a finite root. -/
def LastGood (n : Nat) (last : Option (Root × Shared)) : Prop :=
  ∀ r c, last = some (r, c) → SharedGood n (.eps r) c

theorem Shared.start_good (n : Nat) (last : Option (Root × Shared)) (t : Point)
    (h : LastGood n last) : SharedGood n t (Shared.start last t) := by
  have hf : ∀ r, (Shared.fresh r).1.get = r.prods := fun _ => rfl
  cases t with
  | negInf => trivial
  | root r => exact hf r
  | eps r =>
    have hfe : SharedGood n (.eps r) (Shared.fresh r) := ⟨hf r, by simp [Shared.fresh]⟩
    rcases last with _ | ⟨r', c⟩
    · exact hfe
    · simp only [Shared.start]
      split
      · rename_i he
        have : r = r' := by simpa [withPtrEq] using he
        subst this
        exact h r c rfl
      · exact hfe

/-- Coefficient and sign caches whose entries are right for their polynomials. -/
def CacheGood (n : Nat) (t : Point) (qs : Array (Option (ListPoly × ListPoly.Quadratic)))
    (ss : Array (Option (ListPoly × Sign))) : Prop :=
  (∀ (i : Nat) p q, qs[i]? = some (some (p, q)) → q = ListPoly.quadratic n p) ∧
  ∀ (i : Nat) p s, ss[i]? = some (some (p, s)) → s = t.sign n p

theorem Shared.next_good (n : Nat) (t : Point) (c : Shared) (qs ss) (hc : SharedGood n t c)
    (h : CacheGood n t qs ss) : LastGood n (Shared.next t c ss) := by
  intro r c' he
  cases t with
  | root r₀ =>
    simp only [Shared.next, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hc, fun i p s hs => h.2 i p s hs⟩
  | negInf | eps _ => cases he

/-- The coefficients of `p` in coordinate `n`, from slot `i` of `qs` when it
holds `p`, else computed and stored there. -/
def coeffsAt (n : Nat) (p : ListPoly) (i : Nat) (qs : Array (Option (ListPoly × ListPoly.Quadratic))) :
    ListPoly.Quadratic × Array (Option (ListPoly × ListPoly.Quadratic)) :=
  match qs[i]? with
  | some (some (p', q)) =>
    if p' == p then (q, qs) else let q := ListPoly.quadratic n p; (q, qs.setIfInBounds i (some (p, q)))
  | _ => let q := ListPoly.quadratic n p; (q, qs.setIfInBounds i (some (p, q)))

/-- A sign-cache miss: compute the sign of `p` at `t` and store it at slot `i`. -/
def signMiss (n : Nat) (t : Point) (c : Shared) (p : ListPoly) (i : Nat)
    (qs : Array (Option (ListPoly × ListPoly.Quadratic))) (ss : Array (Option (ListPoly × Sign))) :
    Sign × Array (Option (ListPoly × ListPoly.Quadratic)) × Array (Option (ListPoly × Sign)) :=
  let r := coeffsAt n p i qs
  let s := signWith t c p i r.1
  (s, r.2, ss.setIfInBounds i (some (p, s)))

/-- The sign of `p` at `t`, from slot `i` of `ss` when it holds `p`, else
computed and stored there. -/
def signAt (n : Nat) (t : Point) (c : Shared) (p : ListPoly) (i : Nat)
    (qs : Array (Option (ListPoly × ListPoly.Quadratic))) (ss : Array (Option (ListPoly × Sign))) :
    Sign × Array (Option (ListPoly × ListPoly.Quadratic)) × Array (Option (ListPoly × Sign)) :=
  match ss[i]? with
  | some (some (p', s)) => if p' == p then (s, qs, ss) else signMiss n t c p i qs ss
  | _ => signMiss n t c p i qs ss

private theorem getElem?_setIfInBounds_some {α : Type} {a : Array α} {i j : Nat} {x y : α}
    (h : (a.setIfInBounds i x)[j]? = some y) : y = x ∨ a[j]? = some y := by
  rw [Array.getElem?_setIfInBounds] at h
  split at h
  · split at h
    · exact .inl (Option.some.inj h).symm
    · cases h
  · exact .inr h

private theorem coeffsAt_spec (n : Nat) (p : ListPoly) (i : Nat)
    (qs : Array (Option (ListPoly × ListPoly.Quadratic)))
    (hq : ∀ (i : Nat) p q, qs[i]? = some (some (p, q)) → q = ListPoly.quadratic n p) :
    (coeffsAt n p i qs).1 = ListPoly.quadratic n p ∧
      ∀ (j : Nat) p' q, (coeffsAt n p i qs).2[j]? = some (some (p', q)) → q = ListPoly.quadratic n p' := by
  have hset : ∀ (j : Nat) p' q, (qs.setIfInBounds i (some (p, ListPoly.quadratic n p)))[j]? = some (some (p', q)) →
      q = ListPoly.quadratic n p' := by
    intro j p' q h
    rcases getElem?_setIfInBounds_some h with h | h
    · cases h; rfl
    · exact hq j p' q h
  unfold coeffsAt
  split
  · rename_i p₀ q₀ h
    split
    · rename_i he
      have : p₀ = p := by simpa using he
      subst this
      exact ⟨hq i p₀ q₀ h, hq⟩
    · exact ⟨rfl, hset⟩
  · exact ⟨rfl, hset⟩

private theorem signAt_spec (n : Nat) (t : Point) (c : Shared) (p : ListPoly) (i : Nat)
    (qs : Array (Option (ListPoly × ListPoly.Quadratic))) (ss : Array (Option (ListPoly × Sign)))
    (hc : SharedGood n t c) (h : CacheGood n t qs ss) :
    (signAt n t c p i qs ss).1 = t.sign n p ∧
      CacheGood n t (signAt n t c p i qs ss).2.1 (signAt n t c p i qs ss).2.2 := by
  obtain ⟨hq, hs⟩ := h
  have hmiss : (signMiss n t c p i qs ss).1 = t.sign n p ∧
      CacheGood n t (signMiss n t c p i qs ss).2.1 (signMiss n t c p i qs ss).2.2 := by
    obtain ⟨c1, c2⟩ := coeffsAt_spec n p i qs hq
    refine ⟨by simp only [signMiss, c1, signWith_eq n t c p i hc], c2, ?_⟩
    intro j p' s h'
    rcases getElem?_setIfInBounds_some h' with h' | h'
    · cases h'; simp only [c1, signWith_eq n t c p i hc]
    · exact hs j p' s h'
  unfold signAt
  split
  · rename_i p₀ s₀ h
    split
    · rename_i he
      have : p₀ = p := by simpa using he
      subst this
      exact ⟨hs i p₀ s₀ h, hq, hs⟩
    · exact hmiss
  · exact hmiss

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
  | .or φ ψ, terms, qs, ss, h => by
    obtain ⟨e, g⟩ := substituteSlots_spec n t sh cap hc φ terms qs ss h
    simp only [substituteSlots, Slotted.erase, substituteWithin]
    rcases hr : substituteSlots n t sh cap φ terms qs ss with ⟨_ | ⟨f, k⟩, qs', ss'⟩
    · rw [hr] at e g; simp only at e g; simp only [← e]; exact ⟨by first | trivial | rfl, g⟩
    · rw [hr] at e g; simp only at e g ⊢
      obtain ⟨e', g'⟩ := substituteSlots_spec n t sh cap hc ψ k qs' ss' g
      rcases hr' : substituteSlots n t sh cap ψ k qs' ss' with ⟨_ | ⟨f', k'⟩, qs'', ss''⟩
      · rw [hr'] at e' g'; simp only at e' g'; simp only [← e, ← e']; exact ⟨by first | trivial | rfl, g'⟩
      · rw [hr'] at e' g'; simp only at e' g'; simp only [← e, ← e']; exact ⟨by first | trivial | rfl, g'⟩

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

/-- The number of atoms of `φ` plus `k`, read only until it reaches two. -/
def atomsUpTo2 : Formula → Nat → Nat
  | .atom .., k => k + 1
  | .tt, k | .ff, k => k
  | .not φ, k => atomsUpTo2 φ k
  | .and φ ψ, k | .or φ ψ, k => let k := atomsUpTo2 φ k; if 2 ≤ k then k else atomsUpTo2 ψ k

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

theorem disjunctsPlain_eq (n : Nat) (φ : Formula) (budget : Budget) :
    ∀ (pts : List TestPoint) (nodes terms : Nat),
      disjunctsPlain n φ budget pts nodes terms = disjuncts n φ budget pts nodes terms
  | [], _, _ => rfl
  | t :: ts, nodes, terms => by
    simp only [disjunctsPlain, disjuncts, disjunctsPlain_eq n φ budget ts]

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
  | some (_, d) => .declined (.degreeExceeded n d 2)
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
remaining prefix, outermost first, over the partially eliminated matrix. -/
inductive Outcome where
  | success (ψ : Formula)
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

/-- Whether eliminating coordinate `j` of the normalized matrix `φ` as
coordinate `m` is worth an attempt: it has a Gauss pivot, whose work is
capped; or its degree exceeds two, a cheap decline; or `pointBound` times
the size of `φ`, `size = (Formula.nodeCount φ, Formula.termCount φ)`, fits the
node and term budgets. A size decline still builds
output up to the budget, so a predicted one is not attempted. `ps` lists the
distinct atom polynomials of `φ`. The degree at `j` is read from them, and the
point bound from their images and those of the restricting equations under the
exchange of `j` and `m`. When every exponent vector of `φ` is longer than `j`
and `m`, as on a valid matrix, the exchange is injective, so these are the
distinct atom polynomials and the equations of the exchanged matrix. -/
def feasible (q : Quantifier) (m : Nat) (φ : Formula) (ps : List ListPoly) (size : Nat × Nat)
    (budget : Budget) (j : Nat) : Bool :=
  Order.pivot q j m φ || decide (2 < degreeAt j ps) ||
    let swap (p : ListPoly) := if j = m then p else ListPoly.swap j m p
    let k := pointBoundOf m ((Gauss.equations (q == .forallReal) φ).map swap) (ps.map swap)
    decide (k * size.1 ≤ budget.maxNodes) && decide (k * size.2 ≤ budget.maxTerms)

/-- The candidates for eliminating coordinate `n + b` of a block starting at
`n`: by `Order.order` those that are `feasible`, or only `n + b` when
`budget.reorder` is off. The distinct atom polynomials and the size of the
normalized matrix are computed once: `Order.orderBy` ranks by the degrees
`degreeAt` reads from those polynomials, and `feasible` uses them for its
degree cutoff and point bound. -/
def candidates (q : Quantifier) (n b : Nat) (slots : List Nat) (φ : Formula) (budget : Budget) :
    List Nat :=
  if budget.reorder then
    let ψ := Formula.normalizeAtoms φ
    let ps := ListPoly.distinct (Formula.polys ψ)
    let size := (Formula.nodeCount ψ, Formula.termCount ψ)
    (Order.orderBy q n b slots ψ (degreeAt · ps)).filter (feasible q (n + b) ψ ps size budget)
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

theorem candidatesAt_eq (q : Quantifier) (n b : Nat) (slots : Array Nat) (φ : Formula)
    (budget : Budget) : candidatesAt q n b slots φ budget = candidates q n b slots.toList φ budget := by
  unfold candidatesAt candidates
  split <;> rfl

theorem plannedAt_eq (q : Quantifier) (n b : Nat) (slots : Array Nat) (φ : Formula)
    (budget : Budget) (order : List Nat) :
    plannedAt q n b slots φ budget order = planned q n b slots.toList φ budget order := by
  cases order <;> simp only [plannedAt, planned, candidatesAt_eq]

theorem getD_toList (a : Array Nat) (i d : Nat) : a.getD i d = a.toList.getD i d := by
  simp [List.getD_eq_getElem?_getD]

/-- `elimBlock` with the slots in an array, so that each step reads a slot, exchanges
one and drops the last in constant time. -/
def elimBlockAt (q : Quantifier) (n : Nat) (budget : Budget) :
    Nat → Array Nat → List Nat → Formula → Outcome
  | 0, _, _, φ => .success φ
  | b + 1, slots, order, φ =>
    if ¬ φ.Valid (n + b + 1) then .residual (List.replicate (b + 1) q) φ .malformed else
    match elimFirst q (n + b) φ budget (fun j => slots.getD (j - n) j)
        (plannedAt q n b slots φ budget order) with
    | .success (j, ψ) =>
      elimBlockAt q n budget b ((slots.setIfInBounds (j - n) (slots.getD b (n + b))).shrink b)
        order.tail ψ
    | .declined r => .residual (List.replicate (b + 1) q) φ r

theorem elimBlockAt_eq (q : Quantifier) (n : Nat) (budget : Budget) (b : Nat) :
    ∀ (slots : Array Nat) (order : List Nat) (φ : Formula),
      elimBlockAt q n budget b slots order φ = elimBlock q n budget b slots.toList order φ := by
  induction b with
  | zero => intro _ _ _; rfl
  | succ b ih =>
    intro slots order φ
    simp only [elimBlockAt, elimBlock, plannedAt_eq, getD_toList]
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

/-- Eliminate the blocks `bs` over the free arity `n`, innermost first, under
the plan `plan`, one elimination order per block of `bs`. -/
def qeBlocks (n : Nat) (budget : Budget) :
    List (Quantifier × Nat) → List (List Nat) → Formula → Outcome
  | [], _, φ => .success φ
  | (q, b) :: bs, plan, φ =>
    match qeBlocks (n + b) budget bs plan.tail φ with
    | .success ψ => elimBlock q n budget b ((List.range b).map (n + ·)) (plan.headD []) ψ
    | .residual qs' ψ r => .residual (List.replicate b q ++ qs') ψ r

/-- Eliminate the prefix `qs` over the free arity `n`, innermost block first,
without validating the matrix. -/
def qeAux (n : Nat) (qs : List Quantifier) (φ : Formula) (budget : Budget)
    (plan : List (List Nat) := []) : Outcome :=
  qeBlocks n budget (blocks qs) plan φ

/-- Eliminate the prefix `qs` over the free arity `n`, innermost block first,
in the order `Order.order` within a block, or that of `plan`, one elimination
order per maximal block of `qs`, outermost first. The matrix must have arity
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

/-- Decide a sentence: eliminate every quantifier and evaluate. -/
def decide? (qs : List Quantifier) (φ : Formula) (budget : Budget := {})
    (plan : List (List Nat) := []) : Option Bool :=
  match qe 0 qs φ budget plan with
  | .success ψ => some (evalClosed ψ)
  | .residual .. => none

/-- A formula with quantifiers under connectives, its leaves list-form
matrices. A leaf under `k` binders of a tree of arity `n` has arity `n + k`. -/
inductive Tree where
  | body (φ : Formula)
  | not (t : Tree)
  | and (s t : Tree)
  | or (s t : Tree)
  | iff (s t : Tree)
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
      | .success χ => .success (mkAnd (mkOr (mkNot ψ) χ) (mkOr (mkNot χ) ψ))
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

theorem evalClosed_mkNot (φ : Formula) : evalClosed (mkNot φ) = !evalClosed φ := by
  cases φ <;> rfl

theorem evalClosed_mkAnd (φ ψ : Formula) :
    evalClosed (mkAnd φ ψ) = (evalClosed φ && evalClosed ψ) := by
  cases φ <;> cases ψ <;> simp [mkAnd, evalClosed]

theorem evalClosed_mkOr (φ ψ : Formula) :
    evalClosed (mkOr φ ψ) = (evalClosed φ || evalClosed ψ) := by
  cases φ <;> cases ψ <;> simp [mkOr, evalClosed]

/-- `nested` with the value of `evalClosed` on its output (`nestedVal_eq`), computed from
the values of the subformulas. An `iff` uses each side's result twice, and those results
are shared, so `evalClosed` on the output of an `iff` chain of depth `h` can take
`Θ(2ʰ)` steps. Here each connective node of the tree takes constant time beyond its
children; a leaf matrix, and each output of `elimQuant`, is evaluated by `evalClosed`.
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
        .success (mkAnd (mkOr (mkNot ψ) χ) (mkOr (mkNot χ) ψ), (!v || w) && (!w || v))
      | .declined r => .declined r
    | .declined r => .declined r
  | .quant q t =>
    match nestedVal (n + 1) t budget with
    | .success (ψ, _) => withVal (elimQuant q n ψ budget)
    | .declined r => .declined r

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
      simp [withVal, evalClosed_mkNot, evalClosed_mkAnd, evalClosed_mkOr]
  | quant q t ih =>
    simp only [nestedVal, nested, ih]
    cases nested (n + 1) t budget <;> rfl

/-- `decideTree` by `nestedVal`. -/
def decideTreeImpl (t : Tree) (budget : Budget := {}) : Option Bool :=
  match nestedVal 0 t budget with
  | .success (_, v) => some v
  | .declined _ => none

@[csimp] theorem decideTree_eq_decideTreeImpl : @decideTree = @decideTreeImpl := by
  funext t budget
  rw [decideTree, decideTreeImpl, nestedVal_eq]
  cases nested 0 t budget <;> rfl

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
      List TestPoint → Nat → Nat → m (ElimResult (List Formula))
  | _, _, [], _, _ => pure (.success [])
  | qs, last, t :: ts, nodes, terms => do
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
    match ← disjunctsFromM tick n φ u budget false qs last ts nodes terms with
      | .success ds => pure (.success (d :: ds))
      | .declined r => pure (.declined r)

theorem disjunctsFromM_id (n : Nat) (φ : Kernel.Slotted) (u : Nat) (budget : Budget) :
    ∀ (ticked : Bool) (pts : List TestPoint) (qs : Array (Option (ListPoly × ListPoly.Quadratic)))
      (last : Option (Root × Kernel.Shared)) (nodes terms : Nat),
      Id.run (disjunctsFromM (pure ()) n φ u budget ticked qs last pts nodes terms) =
        Kernel.disjunctsFrom n φ u budget qs last pts nodes terms
  | _, [], _, _, _, _ => rfl
  | ticked, t :: ts, qs, last, nodes, terms => by
    have e : Id.run (disjunctsFromM (pure ()) n φ u budget ticked qs last (t :: ts) nodes terms) =
        Id.run (disjunctsFromM (pure ()) n φ u budget false qs last (t :: ts) nodes terms) := by
      cases ticked <;> rfl
    rw [e]
    simp only [disjunctsFromM, Kernel.disjunctsFrom, Bool.false_eq_true, ↓reduceIte, pure_bind]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · simp only [Id.run_bind, disjunctsFromM_id n φ u budget false ts]
          split <;> rfl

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

theorem disjunctsM_id (n : Nat) (φ : Formula) (budget : Budget) (pts : List TestPoint)
    (nodes terms : Nat) :
    Id.run (disjunctsM (pure ()) n φ budget pts nodes terms) =
      Kernel.disjuncts n φ budget pts nodes terms := by
  unfold disjunctsM
  split
  · rfl
  · simp only [Id.run_bind]
    rw [disjunctsFromM_id, Kernel.disjunctsFrom_eq, Kernel.erase_slotted]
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
  | some (_, d) => pure (.declined (.degreeExceeded n d 2))
  | none =>
    let pts := Kernel.elimSet n φ
    if budget.maxSteps < pts.length then pure (.declined .stepBudget)
    else do
      match ← disjunctsM tick n φ budget pts 0 0 with
      | .success ds => pure (.success (mkOrList ds))
      | .declined r => pure (.declined r)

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
      match ← elimFirstM tick q (n + b) φ budget (fun j => slots.getD (j - n) j) none
          (Kernel.plannedAt q n b slots φ budget order) with
      | .success (j, ψ) =>
        note j ψ
        elimBlockM tick note q n budget b
          ((slots.setIfInBounds (j - n) (slots.getD b (n + b))).shrink b) order.tail ψ
      | .declined r => pure (.residual (List.replicate (b + 1) q) φ r)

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
    · simp only [Id.run_bind, pure_bind, elimFirstM_id, Kernel.elimFirstFrom_eq]
      split
      · exact ih _ _ _
      · rfl

/-- `Kernel.qeBlocks`, running `tick` before each candidate and test point, and
`note n j ψ` after each step of the block starting at `n` that eliminates
coordinate `j`, leaving `ψ`. -/
def qeBlocksM {m : Type → Type} [Monad m] (tick : m Unit) (note : Nat → Nat → Formula → m Unit)
    (n : Nat) (budget : Budget) :
    List (Quantifier × Nat) → List (List Nat) → Formula → m Kernel.Outcome
  | [], _, φ => pure (.success φ)
  | (q, b) :: bs, plan, φ => do
    match ← qeBlocksM tick note (n + b) budget bs plan.tail φ with
    | .success ψ =>
      elimBlockM tick (note n) q n budget b ((List.range b).map (n + ·)).toArray (plan.headD []) ψ
    | .residual qs' ψ r => pure (.residual (List.replicate b q ++ qs') ψ r)

theorem qeBlocksM_id (n : Nat) (budget : Budget) (bs : List (Quantifier × Nat))
    (plan : List (List Nat)) (φ : Formula) :
    Id.run (qeBlocksM (pure ()) (fun _ _ _ => pure ()) n budget bs plan φ) =
      Kernel.qeBlocks n budget bs plan φ := by
  induction bs generalizing n plan with
  | nil => rfl
  | cons qb bs ih =>
    obtain ⟨q, b⟩ := qb
    simp only [qeBlocksM, Kernel.qeBlocks, Id.run_bind, ih]
    split
    · rw [elimBlockM_id, Kernel.elimBlockAt_eq, List.toList_toArray]
    · rfl

/-- `Kernel.qeAux`, running `tick` before each candidate and test point, and
`note` after each step as in `qeBlocksM`. -/
def qeAuxM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (qs : List Quantifier)
    (φ : Formula) (budget : Budget) (plan : List (List Nat) := [])
    (note : Nat → Nat → Formula → m Unit := fun _ _ _ => pure ()) : m Kernel.Outcome :=
  qeBlocksM tick note n budget (Kernel.blocks qs) plan φ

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
      | .success χ => pure (.success (mkAnd (mkOr (mkNot ψ) χ) (mkOr (mkNot χ) ψ)))
      | .declined r => pure (.declined r)
    | .declined r => pure (.declined r)
  | .quant q t => do
    match ← nestedM tick (n + 1) t budget with
    | .success ψ => tick; elimQuantM tick q n ψ budget
    | .declined r => pure (.declined r)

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
        pure (.success (mkAnd (mkOr (mkNot ψ) χ) (mkOr (mkNot χ) ψ), (!v || w) && (!w || v)))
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
        simp [Kernel.withVal, Kernel.evalClosed_mkNot, Kernel.evalClosed_mkAnd,
          Kernel.evalClosed_mkOr]
  | quant q t ih =>
    simp only [nestedValM, nestedM, ih, bind_map_left, map_bind]
    refine bind_congr fun r => ?_
    cases r with
    | declined r => simp [Kernel.withVal]
    | success ψ =>
      simp only [map_eq_pure_bind, bind_assoc]
      rfl

theorem nestedValM_id (n : Nat) (t : Kernel.Tree) (budget : Budget) :
    Id.run (nestedValM (pure ()) n t budget) = Kernel.nestedVal n t budget := by
  rw [nestedValM_eq, Kernel.nestedVal_eq, ← nestedM_id]
  rfl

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

/-- Outcome of public quantifier elimination. -/
inductive QeOutcome (n : Nat) where
  | success (ψ : QF n)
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

end Hex.VirtualSubst
