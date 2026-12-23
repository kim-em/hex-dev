/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormula.Syntax
public import HexMvFactor.Factor
public import Std.Data.HashSet.Lemmas
public import Std.Data.HashMap.Lemmas

@[expose] public section

/-!
Recursive views of integer polynomials used by projection and lifting.

Coordinates are assigned in increasing index order. The *level* of a
polynomial is one more than its largest occurring coordinate, so a level
`k + 1` polynomial is univariate in its main variable `x_k` over
coefficients in `x_0, …, x_{k-1}`.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

namespace Poly

variable {n : Nat}

/-- One more than the largest coordinate with a positive exponent in `m`. -/
def monoLevel (m : Mono n) : Nat :=
  (List.range n).foldl (fun acc i => if m.toArray.getD i 0 != 0 then i + 1 else acc) 0

/-- One more than the largest occurring coordinate; zero for constants. -/
def level (p : Poly n) : Nat :=
  p.termsList.foldl (fun acc t => max acc (monoLevel t.1)) 0

/-- Exponent of coordinate `k` in a monomial, zero out of range. -/
def expAt (k : Nat) (m : Mono n) : Nat := m.toArray.getD k 0

/-- Replace the exponent of coordinate `k`. -/
def setExp (k e : Nat) (m : Mono n) : Mono n := m.setIfInBounds k e

/-- Degree in coordinate `k`. -/
def degIn (k : Nat) (p : Poly n) : Nat :=
  p.termsList.foldl (fun acc t => max acc (expAt k t.1)) 0

/-- Dense coefficients in coordinate `k`, lowest degree first. The array has
`degIn k p + 1` entries, and is `#[0]` for the zero polynomial. -/
def coeffsIn (k : Nat) (p : Poly n) : Array (Poly n) :=
  let d := degIn k p
  let buckets : Array (List (Mono n × Int)) :=
    p.termsList.foldl (fun acc (m, c) =>
      let e := expAt k m
      acc.modify e ((setExp k 0 m, c) :: ·)) (Array.replicate (d + 1) [])
  buckets.map MvPoly.ofTerms

/-- Terms of degree below `d` in coordinate `k`. -/
def truncIn (k d : Nat) (p : Poly n) : Poly n :=
  MvPoly.ofTerms (p.termsList.filter fun t => expAt k t.1 < d)

/-- Derivative with respect to coordinate `k`. -/
def derivIn (k : Nat) (p : Poly n) : Poly n :=
  MvPoly.ofTerms <| p.termsList.filterMap fun (m, c) =>
    let e := expAt k m
    if e = 0 then none else some (setExp k (e - 1) m, c * e)

/-- Successive reducta in coordinate `k`: `p`, then `p` without its leading
coefficient, and so on, keeping only nonzero polynomials. -/
def reductaIn (k : Nat) (p : Poly n) : List (Poly n) :=
  go (degIn k p + 1) p
where
  /-- The reducta of `q`, stopping after `fuel` steps; the fuel `degIn k p + 1` suffices, since
  each truncation lowers the degree in coordinate `k`. -/
  go : Nat → Poly n → List (Poly n)
    | 0, _ => []
    | fuel + 1, q =>
      if q = 0 then [] else
      let d := degIn k q
      if d = 0 then [q] else q :: go fuel (truncIn k d q)

/-- Whether the polynomial is a constant. -/
def isConst (p : Poly n) : Bool := p.termsList.all fun t => t.1.toArray.all (· == 0)

/-- Integer content, positive for nonzero polynomials. -/
def intContent (p : Poly n) : Nat :=
  p.termsList.foldl (fun g t => Nat.gcd g t.2.natAbs) 0

/-- The primitive part with positive leading coefficient in the lexicographic
order. Zero stays zero. -/
def normalize (p : Poly n) : Poly n :=
  match p.termsList.getLast? with
  | none => 0
  | some (_, lc) =>
    let g : Int := intContent p
    let s : Int := if lc < 0 then -g else g
    MvPoly.ofTerms (p.termsList.map fun (m, c) => (m, c / s))

/-- The body of `factorsM` and `factorsEIO`, inlined into each so that each compiles one copy
of the factorization. -/
@[inline] def factorsCore {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (p : Poly n) :
    m (List (Poly n)) :=
  if p = 0 || isConst p then pure [] else do
  let raw : List (Poly n) := match ← MvFactor.factorM tick p with
    | .ok d => d.raw.factors.map (·.factor)
    | .error part => part.found.raw.factors.map (·.factor)
  pure ((raw.map normalize).filter fun f => !isConst f)

/-- Nonconstant factors of `p`, normalized and without multiplicity, with
`tick` reaching the loops of the factorization (`MvFactor.factorM`), so a
caller in `CoreM` can raise the heartbeat error inside it; the final check of
the decomposition is a pure fold and does not poll. Uses the checked bounded
factorizer and falls back to its checked coarse answer. Only the products of
the factors are checked, so they need not be irreducible.

Not specialized: `Poly.factorsM` is compiled once, for integer polynomials in
lexicographic order, and takes the caller's `Monad` instance and `tick` as
arguments, rather than being copied with the whole factorization into each
concrete-monad specialization of each caller. In that copy every bind goes
through the `Monad` dictionary, so the native stack grows by one closure
application per tick until the call returns; callers in `EIO` reach
`factorsEIO` instead, through `Factorizer`. -/
@[nospecialize] def factorsM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (p : Poly n) :
    m (List (Poly n)) :=
  factorsCore tick p

/-- `factorsM` compiled once for `EIO ε`, where binds are direct calls and the
factorization's loops run in constant native stack. -/
@[noinline] def factorsEIO {ε : Type} (tick : EIO ε Unit) (p : Poly n) :
    EIO ε (List (Poly n)) :=
  factorsCore tick p

/-- Nonconstant factors of `p`, normalized and without multiplicity:
`factorsM` with no tick. -/
def factors (p : Poly n) : List (Poly n) :=
  Id.run (factorsM (pure ()) p)

end Poly

/-- How a ticked caller factors: by default through the shared generic copy
`Poly.factorsM`, and in `EIO ε` through `Poly.factorsEIO`. Ticked functions that
factor take `[Factorizer m]`, so their specializations at `EIO ε` call the
`EIO` copy; any other monad gets the default instance. -/
class Factorizer (m : Type → Type) where
  /-- The nonconstant factors of `p`, normalized and without multiplicity. -/
  factors {n : Nat} : m Unit → Poly n → m (List (Poly n))

/-- The default factorizer for monads with `MonadCharge`, using `Poly.factorsM`. -/
instance (priority := low) {m : Type → Type} [Monad m] [MonadCharge m] : Factorizer m :=
  ⟨Poly.factorsM⟩

/-- The factorizer for `EIO ε`, using `Poly.factorsEIO`. -/
instance {ε : Type} : Factorizer (EIO ε) := ⟨Poly.factorsEIO⟩

/-- The largest dense coefficient array that `Poly.coeffsIn` allocates for a polynomial of
`φ`: the maximum, over its atoms' terms and coordinates `k`, of the exponent of `x_k` plus one,
which is `Poly.degIn k p + 1` at the largest; `0` when `φ` has no nonconstant term. The
tactics compare it with `Hex.Reflect.denseLimit` before they search. -/
def denseSize (φ : RealFormula.QF n) : Nat :=
  φ.polys.foldl (fun acc p => p.termsList.foldl (fun acc t =>
    t.1.toArray.foldl (fun acc e => if e == 0 then acc else max acc (e + 1)) acc) acc) 0

/-- The name of the guard on `denseSize`. -/
def denseName : String := "dense coefficients (uninterruptible-evaluation guard)"

/-- The decline when `φ`'s `denseSize` exceeds `limit`, ending with `remedy`, how to get past
the limit; or `none`. -/
def denseDecline? (limit : Nat) (remedy : String) (φ : RealFormula.QF n) : Option String :=
  let r := denseSize φ
  if r ≤ limit then none
  else some s!"{denseName} exceeded: limit {limit}, requested {r}; {remedy}"

/-- The size the projection guard measures for `p`: the maximum over its terms and coordinates
of the exponent plus one, the largest dense coefficient array that `Poly.coeffsIn` allocates for
`p` in a coordinate it depends on. By the guard's convention a constant measures `0` (as in
`denseSize` of the input), though `coeffsIn` allocates one slot for it. -/
def Poly.denseSize (p : Poly n) : Nat :=
  p.termsList.foldl (fun acc t =>
    t.1.toArray.foldl (fun acc e => if e == 0 then acc else max acc (e + 1)) acc) 0

/-- The name of the guard on the `Poly.denseSize` of projection outputs. A projection can
raise degrees far above its input's (`Res_x(x - z^a, y - x^b) = ±(y - z^(ab))`) while its
sparse arithmetic stays cheap; the guard declines before such an output is factored, viewed
densely or lifted over. `denseName` bounds the input, this guard the projections that the
search and the decomposition compute and that certificate export recomputes. -/
def projectionName : String := "projection coefficients (uninterruptible-evaluation guard)"

/-- The default limit of the projection guard: `Hex.Reflect.denseLimit` at Lean's default
`maxHeartbeats`. The `nra` and `cad` tactics replace it with `denseLimit` of the current
`maxHeartbeats`. -/
def projectionLimit : Nat := 200000000

/-- The decline when a polynomial of `ps` has `Poly.denseSize` above `limit`, or `none`;
`remedy` says how to raise the limit. -/
def projectionDecline? (limit : Nat) (remedy : String) (ps : List (Poly n)) : Option String :=
  let r := ps.foldl (fun acc p => max acc (Poly.denseSize p)) 0
  if r ≤ limit then none
  else some s!"{projectionName} exceeded: limit {limit}, requested {r}; {remedy}"

/-- `List.flatMapM` in `Id` is `List.flatMap`. -/
theorem idRun_flatMapM {α β : Type} (f : α → Id (List β)) (l : List α) :
    Id.run (l.flatMapM f) = l.flatMap (fun a => Id.run (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMapM_cons, List.flatMap_cons, ← ih]
    rfl

/-- `List.allM` in `Id` is `List.all`. -/
theorem idRun_allM {α : Type} (f : α → Id Bool) (l : List α) :
    Id.run (l.allM f) = l.all (fun a => Id.run (f a)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.allM_cons, List.all_cons, Id.run_bind, ← ih]
    generalize Id.run (f a) = b
    cases b <;> rfl

/-- Insert `p` unless it is already present. -/
def insertNew [BEq α] (xs : List α) (p : α) : List α :=
  if xs.contains p then xs else xs ++ [p]

/-- Hash of an exponent vector, through its array. -/
instance : Hashable (Mono n) := ⟨fun m => hash m.toArray⟩

/-- `List.eraseDups` by a key computed once per element, keeping the first
occurrence, with a hash set of the keys seen; runs `tick` before each element. -/
def eraseDupsOnM {m : Type → Type} [Monad m] {α κ : Type} [BEq κ] [Hashable κ]
    (tick : m Unit) (key : α → κ) (l : List α) : m (List α) :=
  go ∅ l []
where
  /-- Scan `l`, pushing onto the reversed accumulator `acc` each element whose key is not in
  `seen`, and return the accumulator in order. `seen` holds the keys of `acc`. -/
  go (seen : Std.HashSet κ) : List α → List α → m (List α)
    | [], acc => pure acc.reverse
    | a :: l, acc => do
      tick
      let k := key a
      if seen.contains k then go seen l acc else go (seen.insert k) l (a :: acc)

/-- The index of the first occurrence of each polynomial of `fam`, keyed by its term list
(`MvPoly.termsList`, which decides `==`): a hash-map replacement for `fam.findIdx? (· == p)`
when many members are looked up in one family. -/
def indexOf (fam : List (Poly n)) : Std.HashMap (List (Mono n × Int)) Nat :=
  fam.zipIdx.foldl (fun m (p, i) => if m.contains p.termsList then m else m.insert p.termsList i)
    {}

/-- `eraseDupsOnM` without ticks. -/
def eraseDupsOn {α κ : Type} [BEq κ] [Hashable κ] (key : α → κ) (l : List α) : List α :=
  Id.run (eraseDupsOnM (pure ()) key l)

/-- `eraseDupsOnM` with the trivial tick in `Id` is `eraseDupsOn`. -/
theorem eraseDupsOnM_id {α κ : Type} [BEq κ] [Hashable κ] (key : α → κ) (l : List α) :
    Id.run (eraseDupsOnM (pure ()) key l) = eraseDupsOn key l := rfl

/-- The loop of `eraseDupsOnM` is `List.eraseDupsBy.loop` while its hash set
holds the keys of its accumulator, for a key that decides `==`. -/
theorem eraseDupsOnM.go_eq {α κ : Type} [BEq α] [BEq κ] [Hashable κ] [EquivBEq κ]
    [LawfulHashable κ] (key : α → κ) (h : ∀ a b : α, (a == b) = (key a == key b))
    (l : List α) (seen : Std.HashSet κ) (acc : List α)
    (hs : ∀ a, seen.contains (key a) = acc.any (a == ·)) :
    Id.run (eraseDupsOnM.go (pure ()) key seen l acc) = List.eraseDupsBy.loop (· == ·) l acc := by
  induction l generalizing seen acc with
  | nil => rfl
  | cons a l ih =>
    simp only [eraseDupsOnM.go, List.eraseDupsBy.loop, pure_bind, hs a]
    cases hc : acc.any (a == ·)
    · refine ih _ _ fun b => ?_
      rw [Std.HashSet.contains_insert, hs b, List.any_cons, h b a, BEq.comm]
    · exact ih _ _ hs

/-- With a key that decides `==`, `eraseDupsOn` is `List.eraseDups`. -/
theorem eraseDupsOn_eq {α κ : Type} [BEq α] [BEq κ] [Hashable κ] [EquivBEq κ]
    [LawfulHashable κ] (key : α → κ) (h : ∀ a b : α, (a == b) = (key a == key b))
    (l : List α) : eraseDupsOn key l = l.eraseDups :=
  eraseDupsOnM.go_eq key h l ∅ [] (by simp)

/-- Inserting each element of `l` unless present, after `acc`. -/
theorem foldl_insertNew_eq [BEq α] (l acc : List α) :
    l.foldl insertNew acc = List.eraseDupsBy.loop (· == ·) l acc.reverse := by
  induction l generalizing acc with
  | nil => simp [List.eraseDupsBy.loop]
  | cons a l ih =>
    simp only [List.foldl_cons, insertNew, List.eraseDupsBy.loop, List.any_reverse]
    rw [List.contains_eq_any_beq]
    cases acc.any (a == ·) <;> simp [ih]

/-- Inserting each element unless present is `List.eraseDups`. -/
theorem foldl_insertNew [BEq α] [LawfulBEq α] (l : List α) :
    l.foldl insertNew [] = l.eraseDups := by
  simpa [List.eraseDups, List.eraseDupsBy] using foldl_insertNew_eq l []

/-- Two polynomials are `==` exactly when their term lists are `==`. -/
theorem Poly.beq_termsList (p q : Poly n) : (p == q) = (p.termsList == q.termsList) := by
  apply Bool.eq_iff_iff.2
  simp only [beq_iff_eq]
  exact ⟨congrArg _, MvPoly.termsList_inj⟩

/-- Union preserving the first occurrence order, with a hash set of the term
lists of `xs`. -/
def union (xs ys : List (Poly n)) : List (Poly n) :=
  Id.run (eraseDupsOnM.go (pure ()) MvPoly.termsList
    (xs.foldl (fun s p => s.insert p.termsList) ∅) ys xs.reverse)

/-- `union xs ys` appends to `xs` the elements of `ys` not already present, in order, by
folding `insertNew`. -/
theorem union_eq (xs ys : List (Poly n)) : union xs ys = ys.foldl insertNew xs := by
  rw [union, foldl_insertNew_eq, eraseDupsOnM.go_eq _ Poly.beq_termsList]
  intro a
  suffices ∀ (s : Std.HashSet (List (Mono n × Int))) (xs : List (Poly n)),
      (xs.foldl (fun s p => s.insert p.termsList) s).contains a.termsList =
        (s.contains a.termsList || xs.any (a == ·)) by
    simp [this, List.any_reverse]
  intro s xs
  induction xs generalizing s with
  | nil => simp
  | cons b xs ih =>
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert, List.any_cons, Poly.beq_termsList a b,
      BEq.comm]
    cases (a.termsList == b.termsList) <;> simp

/-- Union of the lists of `ls`, preserving the first occurrence order, with one
hash set of term lists. -/
def unionAll (ls : List (List (Poly n))) : List (Poly n) :=
  eraseDupsOn MvPoly.termsList ls.flatten

/-- `unionAll ls` is the left fold of `union` over `ls`, starting from `[]`. -/
theorem unionAll_eq (ls : List (List (Poly n))) : unionAll ls = ls.foldl union [] := by
  rw [show (union : List (Poly n) → _ → _) = fun xs ys => ys.foldl insertNew xs from
    funext fun xs => funext (union_eq xs)]
  simp only [unionAll, eraseDupsOn_eq _ Poly.beq_termsList, ← foldl_insertNew, List.foldl_flatten]

/-- Nonconstant normalized factors of all inputs, without duplicates, in order
of first occurrence. -/
def factorSet (ps : List (Poly n)) : List (Poly n) :=
  eraseDupsOn MvPoly.termsList (ps.flatMap Poly.factors)

/-- `factorSet ps` is the left fold over `ps` that takes the `union` of the accumulator with
`Poly.factors p`. -/
theorem factorSet_eq (ps : List (Poly n)) :
    factorSet ps = ps.foldl (fun acc p => union acc (Poly.factors p)) [] := by
  simp only [factorSet, eraseDupsOn_eq _ Poly.beq_termsList, ← foldl_insertNew, List.foldl_flatMap,
    union_eq]

/-- `factorSet` in a monad, running `tick` before and inside each factorization. -/
def factorSetM {m : Type → Type} [Monad m] [Factorizer m] (tick : m Unit) (ps : List (Poly n)) :
    m (List (Poly n)) := do
  return eraseDupsOn MvPoly.termsList (← ps.flatMapM fun p => do tick; Factorizer.factors tick p)

/-- `factorSetM` with the trivial tick in `Id` is `factorSet`. -/
theorem factorSetM_id (ps : List (Poly n)) :
    Id.run (factorSetM (pure ()) ps) = factorSet ps := by
  simp only [factorSetM, factorSet, Id.run_bind, idRun_flatMapM, pure_bind]
  rfl

/-- Factorizations by the term list of the factored polynomial. -/
abbrev FactorCache (n : Nat) := Std.HashMap (List (Mono n × Int)) (List (Poly n))

/-- Every entry of the cache is the factor list of its key. -/
def FactorCache.Valid (c : FactorCache n) : Prop :=
  ∀ (p : Poly n) (f : List (Poly n)), c[p.termsList]? = some f → f = Poly.factors p

/-- The empty cache is valid. -/
theorem FactorCache.valid_empty : (∅ : FactorCache n).Valid := by
  intro p f h
  simp at h

/-- `Poly.factors p` from the cache, or computed and added to it, running
`tick` before and inside a factorization. -/
def factorsCachedM {m : Type → Type} [Monad m] [Factorizer m] (tick : m Unit) (p : Poly n) :
    StateT (FactorCache n) m (List (Poly n)) := fun c =>
  match c[p.termsList]? with
  | some f => pure (f, c)
  | none => do
    tick
    let f ← Factorizer.factors tick p
    pure (f, c.insert p.termsList f)

/-- `factorSetM` with a cache of factorizations. -/
def factorSetCachedM {m : Type → Type} [Monad m] [Factorizer m] (tick : m Unit) (ps : List (Poly n)) :
    StateT (FactorCache n) m (List (Poly n)) := do
  return eraseDupsOn MvPoly.termsList (← ps.flatMapM (factorsCachedM tick))

/-- If `hc : c.Valid`, then `factorsCachedM` with the trivial tick in `Id`, run from `c`,
returns `Poly.factors p` and leaves a valid cache. -/
theorem factorsCachedM_run (p : Poly n) (c : FactorCache n) (hc : c.Valid) :
    (Id.run ((factorsCachedM (pure ()) p).run c)).1 = Poly.factors p ∧
      (Id.run ((factorsCachedM (pure ()) p).run c)).2.Valid := by
  simp only [StateT.run, factorsCachedM]
  cases h : c[p.termsList]? with
  | some f => exact ⟨hc p f h, hc⟩
  | none =>
    refine ⟨rfl, fun q f hq => ?_⟩
    change (c.insert p.termsList (Poly.factors p))[q.termsList]? = some f at hq
    rw [Std.HashMap.getElem?_insert] at hq
    split at hq
    · rename_i hk
      rw [MvPoly.termsList_inj (eq_of_beq hk)] at hq
      exact (Option.some.inj hq).symm
    · exact hc q f hq

/-- If `hc : c.Valid`, then `factorSetCachedM` with the trivial tick in `Id`, run from `c`,
returns `factorSet ps` and leaves a valid cache. -/
theorem factorSetCachedM_run (ps : List (Poly n)) (c : FactorCache n) (hc : c.Valid) :
    (Id.run ((factorSetCachedM (pure ()) ps).run c)).1 = factorSet ps ∧
      (Id.run ((factorSetCachedM (pure ()) ps).run c)).2.Valid := by
  suffices ∀ (c : FactorCache n), c.Valid →
      (Id.run ((ps.flatMapM (factorsCachedM (pure ()))).run c)).1 = ps.flatMap Poly.factors ∧
        (Id.run ((ps.flatMapM (factorsCachedM (pure ()))).run c)).2.Valid by
    obtain ⟨h1, h2⟩ := this c hc
    exact ⟨by simp only [factorSetCachedM, factorSet, ← h1]; rfl, h2⟩
  induction ps with
  | nil => intro c hc; exact ⟨rfl, hc⟩
  | cons p ps ih =>
    intro c hc
    obtain ⟨h1, h2⟩ := factorsCachedM_run p c hc
    obtain ⟨h3, h4⟩ := ih _ h2
    rw [List.flatMapM_cons, List.flatMap_cons, ← h1, ← h3]
    exact ⟨rfl, h4⟩

end Hex.Coverings
