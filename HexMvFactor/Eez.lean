/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvFactor.Input
public import HexMvGcd.Squarefree.Int
public import HexModArith.WordMod

@[expose] public section

/-!
The bounded EEZ layer for one squarefree component.

This module owns only same-arity point/lift/recombination search.  Recursive
factorization of named-variable content and leading coefficients is supplied
as an arity-lowering callback by `Factor`.  Every Hensel proposal is accepted
by `MvHensel.liftWith`, whose result has already passed exact certificate
replay.
-/

namespace Hex.MvFactor

open Hex
open Hex.MvPoly

/-- Arity-independent failures produced inside one EEZ component. -/
inductive EezFailure where
  /-- Evaluation-point search used `attempts` candidates without a usable point: none was
  accepted, or every accepted point exhausted the supplied primes. `last` is the most
  recent rejection. -/
  | point (attempts : Nat) (last : Option PointReject)
  /-- Multivariate Hensel lifting rejected the constructed input or stopped. -/
  | lift (inner : MvHensel.Failure)
  /-- No grouping within the configured limit of `levels` smaller-block sizes gave a split
  (at two images there is no grouping to try), or the same-arity queue ran out of fuel. -/
  | recombine (levels : Nat)
  /-- Random-word generation failed. -/
  | random (error : RandError)
  deriving Repr

/-- An EEZ failure paired with the generator state reached before the
failure.  Point scouting consumes randomness even when no usable point is
found, so storing this state outside `Failure` is essential for composable
search. -/
structure EezError where
  /-- Why the component search stopped. -/
  reason : EezFailure
  /-- Generator state reached when the search stopped. -/
  rand : Rand

/-- Factors and scalar produced for one squarefree component. -/
structure EezResult {n : Nat} (cmp : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] where
  /-- Integer scalar of the component's factorization. -/
  content : Int
  /-- Factors found, listed with multiplicity, whose product times `content` is the component. -/
  factors : List (MvPoly n Int cmp)
  /-- Generator state after the component search. -/
  rand : Rand

/-- A stopped component with an exact, possibly coarse factor list for the
whole component.  `Factor` can combine this with completed squarefree
components instead of forgetting successful work. -/
structure EezProgress {n : Nat} (cmp : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] where
  /-- The failure that stopped the search, with the generator state at that point. -/
  error : EezError
  /-- Integer scalar of the partial factorization. -/
  content : Int
  /-- Possibly reducible factors whose product times `content` is the component. -/
  factors : List (MvPoly n Int cmp)

/-- Result of trying one point: either final image-certified pieces or a
two-block grouping that must be put back through the EEZ queue. -/
inductive SplitResult {n : Nat}
    (cmp : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] where
  /-- Final pieces, each irreducible: certified by its image at a point, by the degree
  masks of several probes, or by the degree-one rule. -/
  | atoms (factors : List (MvPoly n Int cmp))
  /-- A two-block split whose blocks go back through the EEZ queue. -/
  | grouped (left right : MvPoly n Int cmp)

/-- A nonfatal decline of one accepted point.  Prime exhaustion changes the
point; recombination exhaustion is retained as its own public diagnosis. -/
inductive ProbeDecline where
  /-- No supplied prime gave a valid Hensel input at the point. -/
  | primes
  /-- Recombination at the point tried every mask without a split. -/
  | recombine
  deriving Repr, BEq, DecidableEq

/-- Outcome after trying every accepted probe. -/
inductive ProbeSearch {n : Nat}
    (cmp : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] where
  /-- Some probe produced a split. -/
  | found (result : SplitResult cmp)
  /-- Every probe declined; `reason` is the most specific decline. -/
  | declined (reason : ProbeDecline)

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  [IsMonomialOrder cmp]

/-! # Main-variable heuristic -/

/-- What the main-variable rule compares for one variable `j`: whether the
leading coefficient in `j` is a nonzero constant, its number of terms, and
the degree in `j`. -/
structure MainKey where
  /-- Whether the leading coefficient in `j` is a nonzero constant. -/
  constant : Bool
  /-- The number of terms of the leading coefficient in `j`. -/
  support : Nat
  /-- The degree in `j`. -/
  degree : Nat

/-- The `MainKey` of `j`, read off the terms of `s` without building the
leading coefficient: its terms are those of degree `degreeOf j s` in `j`,
and it is a nonzero constant when the only such term has no other
variable. -/
def mainKey (s : MvPoly (n + 1) Int cmp) (j : Fin (n + 1)) : MainKey :=
  let d := MvPoly.degreeOf j s
  let state := s.termsList.foldl
    (fun (state : Nat × Bool) term =>
      if term.1[j] == d then
        (state.1 + 1, state.2 && term.1.toList.sum == d)
      else state)
    (0, true)
  { constant := state.1 == 1 && state.2, support := state.1, degree := d }

/-- The SPEC's lexicographic preference: constant leading coefficient,
smaller leading-coefficient support, then larger main degree. -/
def MainKey.better (candidate incumbent : MainKey) : Bool :=
  if candidate.constant != incumbent.constant then candidate.constant
  else if candidate.support != incumbent.support then
    candidate.support < incumbent.support
  else incumbent.degree < candidate.degree

/-- Choose a variable which occurs in the subject, computing each variable's
key once. -/
def chooseMain (s : MvPoly (n + 1) Int cmp) : Option (Fin (n + 1)) :=
  match s.vars with
  | [] => none
  | i :: is =>
      some (is.foldl
        (fun (best : Fin (n + 1) × MainKey) j =>
          let key := mainKey s j
          if key.better best.2 then (j, key) else best)
        (i, mainKey s i)).1

/-! # Subset recombination -/

/-- Number of `true` entries in a subset mask. -/
def selectedCount (mask : List Bool) : Nat :=
  mask.foldl (fun count selected => if selected then count + 1 else count) 0

/-- Size of the smaller block of the two-block partition described by `mask`. -/
def maskLevel (mask : List Bool) : Nat :=
  min (selectedCount mask) (mask.length - selectedCount mask)

/-- Boolean vectors with one of the requested cardinalities, in the same
`false`-before-`true` lexicographic order as full mask enumeration.  Branches
whose requested cardinality exceeds the remaining length are discarded
before recursion. -/
def masksWithCounts : (length : Nat) → List Nat → List (List Bool)
  | 0, counts => if counts.contains 0 then [[]] else []
  | length + 1, counts =>
      let counts := counts.filter fun count => count ≤ length + 1
      let withHead := counts.filterMap fun
        | 0 => none
        | count + 1 => some count
      (masksWithCounts length counts).map (false :: ·) ++
        (masksWithCounts length withHead).map (true :: ·)

/-- Level-one representatives: the selected singleton containing index zero,
followed by complements of the other singletons. -/
def singletonMasks (length : Nat) : List (List Bool) :=
  let chosenFirst := (List.range length).map fun i => i == 0
  chosenFirst :: (List.range (length - 1)).map fun omitted =>
    (List.range length).map fun i => i != omitted + 1

/-- Representatives at one smaller-block cardinality.  Requiring the first
bit selects exactly one mask from each complementary pair.  Away from the
half-size tie, both possible cardinalities are generated in one pruned
lexicographic traversal so their old relative order is retained. -/
def masksAtLevel (length level : Nat) : List (List Bool) :=
  if level = 0 || length ≤ level then []
  else if level = 1 then singletonMasks length
  else
    let selected :=
      if 2 * level = length then [level - 1]
      else [level - 1, length - level - 1]
    (masksWithCounts (length - 1) selected).map (true :: ·)

/-- One representative of every proper complementary pair, in increasing
smaller-block cardinality.  Only requested cardinalities are constructed;
in particular level one produces `length` candidates instead of visiting a
power set.  At two images the original split is deliberately not retried. -/
def recombinationMasks (length levels : Nat) : List (List Bool) :=
  if length ≤ 2 then []
  else
    (List.range (min levels (length / 2))).flatMap fun zeroLevel =>
      masksAtLevel length (zeroLevel + 1)

/-- A two-block partition of a probe's univariate images and their assigned
leading coefficients, as selected by a subset mask. -/
structure Grouped {n : Nat}
    (cmp' : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp'] where
  /-- Univariate images in the selected block. -/
  leftImages : List ZPoly
  /-- Univariate images in the complementary block. -/
  rightImages : List ZPoly
  /-- Leading-coefficient assignments for the selected block. -/
  leftLeading : List (MvPoly n Int cmp')
  /-- Leading-coefficient assignments for the complementary block. -/
  rightLeading : List (MvPoly n Int cmp')

/-- Partition parallel lists of images and leading coefficients by a mask, `true` entries
going left.  Returns `none` when the three lists have different lengths. -/
def groupEntries {cmp' : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp'] :
    List Bool → List ZPoly → List (MvPoly n Int cmp') →
      Option (Grouped cmp')
  | [], [], [] => some ⟨[], [], [], []⟩
  | selected :: mask, image :: images, leading :: leadings => do
      let grouped ← groupEntries mask images leadings
      if selected then
        some { grouped with
          leftImages := image :: grouped.leftImages
          leftLeading := leading :: grouped.leftLeading }
      else
        some { grouped with
          rightImages := image :: grouped.rightImages
          rightLeading := leading :: grouped.rightLeading }
  | _, _, _ => none

/-- Collapse one proper subset to a two-image probe. -/
def groupProbe {cmp' : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp'] (probe : Probe n cmp cmp')
    (mask : List Bool) : Option (Probe n cmp cmp') := do
  let grouped ← groupEntries mask probe.images probe.leading
  if grouped.leftImages.isEmpty || grouped.rightImages.isEmpty then none
  else
    some
      { point := probe.point
        images := [MvHensel.uniProduct grouped.leftImages,
          MvHensel.uniProduct grouped.rightImages]
        leading := [MvHensel.mvProduct grouped.leftLeading,
          MvHensel.mvProduct grouped.rightLeading]
        uni := [] }

/-! # Prime, lift, and recombination attempts -/

/-- The word prime `2 ^ 61 - 1` of the modular product test. -/
def productTestPrime : Nat := 2305843009213693951

/-- Coordinate `i` of the `k`-th evaluation point of the modular product test:
`(k · 64 + i + 1) · 0x9E3779B97F4A7C15` modulo `productTestPrime`. -/
def productTestPoint (k i : Nat) : Nat :=
  (k * 64 + i + 1) * 0x9E3779B97F4A7C15 % productTestPrime

/-- `p` evaluated at the `k`-th `productTestPoint` modulo `productTestPrime`.
Compiled code runs `evalModTestImpl`. -/
noncomputable def evalModTest (k : Nat) (p : MvPoly (n + 1) Int cmp) : Nat :=
  let q := productTestPrime
  p.termsList.foldl (fun acc (m, c) =>
    let mono := (List.finRange (n + 1)).foldl
      (fun a i => a * HexArith.powMod (productTestPoint k i.val) m[i] q % q) 1
    (acc + (c % (q : Int)).toNat * mono) % q) 0

/-! ## Word arithmetic for the product test -/

namespace ProductTest

/-- `productTestPrime` as a machine word. -/
def word : UInt64 := 2305843009213693951

/-- `word` is `productTestPrime`. -/
theorem toNat_word : word.toNat = productTestPrime := rfl

/-- The Montgomery context of `productTestPrime`, built once. -/
def ctx : _root_.MontCtx word := _root_.MontCtx.mk word (by decide)

/-- Residues modulo `productTestPrime`, in Montgomery form. -/
abbrev Residue := WordMod ctx

/-- The residue `1`, converted to Montgomery form once. -/
def one : Residue := 1

/-- The residue `one` represents `1`. -/
theorem toNat_one : one.toNat = 1 := by
  rw [one, WordMod.toNat_one, toNat_word]; decide

/-- `powTable a k t x` appends `x, x * a, …, x * a ^ (k - 1)` to `t`. -/
def powTable (a : Residue) : Nat → Array Residue → Residue → Array Residue
  | 0, t, _ => t
  | k + 1, t, x => powTable a k (t.push x) (x * a)

/-- If `t` holds the powers `a ^ j` and `x = a ^ t.size`, then so does
`powTable a k t x`. -/
theorem powTable_spec (a : Residue) (k : Nat) (t : Array Residue) (x : Residue)
    (ht : ∀ (j : Nat) (h : j < t.size), t[j].toNat = a.toNat ^ j % productTestPrime)
    (hx : x.toNat = a.toNat ^ t.size % productTestPrime) :
    ∀ (j : Nat) (h : j < (powTable a k t x).size),
      (powTable a k t x)[j].toNat = a.toNat ^ j % productTestPrime := by
  induction k generalizing t x with
  | zero => exact ht
  | succ k ih =>
      apply ih
      · intro j hj
        rw [Array.getElem_push]
        split
        · exact ht j ‹_›
        · have : j = t.size := by simp at hj; omega
          subst this
          exact hx
      · simp only [Array.size_push, WordMod.toNat_mul, toNat_word, hx,
          Nat.pow_succ, Nat.mod_mul_mod]

/-- The residue of `b ^ e`: entry `e` of the power table `t` when `e` is in
range, and repeated squaring otherwise. It is `b ^ e` when `t` holds the powers
of `b` (`toNat_powAt`). -/
@[inline] def powAt (t : Array Residue) (b e : Nat) : Residue :=
  if h : e < t.size then t[e] else WordMod.ofNat (HexArith.powMod b e productTestPrime)

/-- If `t` holds the powers `b ^ j` modulo `productTestPrime`, then `powAt t b e`
is `b ^ e` modulo `productTestPrime`. -/
theorem toNat_powAt (t : Array Residue) (b : Nat)
    (ht : ∀ (j : Nat) (h : j < t.size), t[j].toNat = b ^ j % productTestPrime)
    (e : Nat) : (powAt t b e).toNat = b ^ e % productTestPrime := by
  unfold powAt
  split
  · exact ht e ‹_›
  · rw [WordMod.toNat_ofNat, toNat_word, HexArith.powMod_eq _ _ _ (by decide), Nat.mod_mod]

/-- The residue of an integer coefficient, without reducing modulo the
`Int` form of `productTestPrime`, which is a heap object. -/
@[inline] def residue : Int → Residue
  | .ofNat c => WordMod.ofNat c
  | .negSucc c => -WordMod.ofNat (c + 1)

/-- `residue c` is `c` reduced modulo `productTestPrime`. -/
theorem toNat_residue (c : Int) :
    (residue c).toNat = (c % (productTestPrime : Int)).toNat := by
  cases c with
  | ofNat c =>
      rw [residue, WordMod.toNat_ofNat, toNat_word, Int.ofNat_eq_natCast]
      omega
  | negSucc c =>
      rw [residue, WordMod.toNat_neg, WordMod.toNat_ofNat, toNat_word]
      unfold productTestPrime
      omega

section Fold

variable (k : Nat) (pts : Vector Nat (n + 1)) (tables : Vector (Array Residue) (n + 1))
  (hpt : ∀ i : Fin (n + 1), pts[i] = productTestPoint k i.val)
  (htab : ∀ (i : Fin (n + 1)) (j : Nat) (h : j < tables[i].size),
    tables[i][j].toNat = pts[i] ^ j % productTestPrime)
include hpt htab

/-- The word fold of `evalModTestImpl` over one monomial computes the `Nat`
monomial value of `evalModTest`, given power tables that hold the powers of the
point coordinates. -/
theorem toNat_monoFold (m : Mono (n + 1)) :
    (Fin.foldl (n + 1) (fun b i => b * powAt tables[i] pts[i] m[i]) one).toNat =
      (List.finRange (n + 1)).foldl (fun b i =>
        b * HexArith.powMod (productTestPoint k i.val) m[i] productTestPrime %
          productTestPrime) 1 := by
  rw [Fin.foldl_eq_finRange_foldl]
  suffices hl : ∀ (l : List (Fin (n + 1))) (bw : Residue) (b : Nat), bw.toNat = b →
      (l.foldl (fun b i => b * powAt tables[i] pts[i] m[i]) bw).toNat =
        l.foldl (fun b i => b * HexArith.powMod (productTestPoint k i.val) m[i]
          productTestPrime % productTestPrime) b from
    hl _ _ _ toNat_one
  intro l
  induction l with
  | nil => intro bw b h; exact h
  | cons i l ih =>
      intro bw b h
      apply ih
      rw [WordMod.toNat_mul, toNat_powAt _ _ (htab i), h, toNat_word, hpt]
      exact congrArg (fun x => b * x % productTestPrime)
        (HexArith.powMod_eq _ _ _ (by decide)).symm

/-- The word fold of `evalModTestImpl` computes the `Nat` fold of `evalModTest`,
given power tables that hold the powers of the point coordinates. -/
theorem toNat_termFold (l : List (Mono (n + 1) × Int)) :
    ∀ (aw : Residue) (a : Nat), aw.toNat = a →
    (l.foldl (fun acc t => acc + residue t.2 *
        Fin.foldl (n + 1) (fun b i => b * powAt tables[i] pts[i] t.1[i]) one) aw).toNat =
      l.foldl (fun acc (x : Mono (n + 1) × Int) =>
        (acc + (x.2 % (productTestPrime : Int)).toNat *
          (List.finRange (n + 1)).foldl (fun b i =>
            b * HexArith.powMod (productTestPoint k i.val) x.1[i] productTestPrime %
              productTestPrime) 1) % productTestPrime) a := by
  induction l with
  | nil => intro aw a h; exact h
  | cons t l ih =>
      intro aw a h
      apply ih
      rw [WordMod.toNat_add, WordMod.toNat_mul, toNat_residue,
        toNat_monoFold k pts tables hpt htab, h, toNat_word, Nat.add_mod_mod]

end Fold

end ProductTest

open ProductTest in
/-- Compiled form of `evalModTest`. The point coordinates are computed once,
each variable gets one table of powers up to its degree in `p` (at most the
number of terms), and every product is a Montgomery multiplication modulo
`productTestPrime`. -/
def evalModTestImpl (k : Nat) (p : MvPoly (n + 1) Int cmp) : Nat :=
  let pts : Vector Nat (n + 1) := Vector.ofFn fun i => productTestPoint k i.val
  let tables : Vector (Array Residue) (n + 1) := Vector.ofFn fun i =>
    powTable (WordMod.ofNat pts[i]) (min (MvPoly.degreeOf i p) p.termCount + 1) #[] one
  (p.foldTerms (fun acc m c =>
    acc + residue c *
      Fin.foldl (n + 1) (fun a i => a * powAt tables[i] pts[i] m[i]) one) 0).toNat

open ProductTest in
/-- `evalModTestImpl` computes `evalModTest`, so compiled code runs the word
arithmetic version. -/
@[csimp] theorem evalModTest_eq_impl : @evalModTest = @evalModTestImpl := by
  funext n cmp _ k p
  unfold evalModTest evalModTestImpl
  dsimp only
  rw [MvPoly.foldTerms_eq_foldl_termsList]
  symm
  apply toNat_termFold
  · intro i
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  · intro i j hj
    simp only [Fin.getElem_fin, Vector.getElem_ofFn] at hj ⊢
    rw [powTable_spec _ _ _ _ (fun j hj => by simp at hj) (by
        rw [toNat_one, Array.size_empty, Nat.pow_zero]; decide),
      WordMod.toNat_ofNat, toNat_word, ← Nat.pow_mod]
  · exact WordMod.toNat_zero

/-- Whether `∏ factors = target`. The degrees of the factors must add up to
those of `target` in every variable, and both sides must take the same value at
two fixed points modulo the word prime `productTestPrime`; a lift that fails
either test is rejected without multiplying it out. One that passes both is
multiplied out and compared exactly, so the answer is the identity itself.

The exact comparison multiplies the factors sparsely. A Kronecker substitution
would span `target`'s whole degree box, and its Horner evaluation costs the
number of terms times the image size, far more than the lift for sparse
targets in several variables. -/
def productIs (factors : List (MvPoly (n + 1) Int cmp))
    (target : MvPoly (n + 1) Int cmp) : Bool :=
  (List.finRange (n + 1)).all (fun v =>
      factors.foldl (fun total g => total + MvPoly.degreeOf v g) 0 ==
        MvPoly.degreeOf v target) &&
    [0, 1].all (fun k =>
      evalModTest k target ==
        factors.foldl (fun acc g => acc * evalModTest k g % productTestPrime) 1) &&
    factors.foldl (· * ·) 1 == target

/-- `MvHensel.lift` on an input that `MvHensel.failure?` has already
accepted, with the product identity of `MvHensel.check` decided by
`productIs`, running `tick` before each lifting step and before the checks.
The route is untrusted: the final `checkDecomp` multiplies the factors out
again, so this check only has to decide which lifts the search accepts. -/
def liftValidM {m : Type → Type} [Monad m] (tick : m PUnit)
    {cmp' : Mono n → Mono n → Ordering} [IsMonomialOrder cmp']
    (inp : MvHensel.Input n cmp cmp') :
    m (Except MvHensel.Failure (MvHensel.Cert n cmp)) := do
  match ← (MvHensel.liftShiftedFastM tick inp).run with
  | none => pure (.error (.reconstruct inp.setup.modulus))
  | some shifted =>
      let factors := MvHensel.reconstruct inp.setup.main inp.setup.point shifted
      tick
      if factors.length == inp.images.length &&
          (List.range inp.images.length).all (fun j =>
            MvHensel.imageAt inp.setup.main cmp' inp.setup.point
                (factors.getD j 0) == inp.images.getD j 0) &&
          (List.range inp.images.length).all (fun j =>
            MvHensel.lcIn inp.setup.main cmp' (factors.getD j 0) ==
              inp.leading.getD j 0) &&
          productIs factors inp.target then
        pure (.ok { factors })
      else pure (.error (.reconstruct inp.setup.modulus))

/-- `MvHensel.liftWithAux` with `liftValidM` on an already accepted input: a
raised exponent is validated before it is lifted, as `MvHensel.lift` does. -/
def liftAcceptedM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    {cmp' : Mono n → Mono n → Ordering} [IsMonomialOrder cmp'] :
    Nat → MvHensel.Input n cmp cmp' → m (Except MvHensel.Failure (MvHensel.Cert n cmp))
  | 0, inp => liftValidM tick inp
  | fuel + 1, inp => do
      match ← liftValidM tick inp with
      | .ok cert => pure (.ok cert)
      | .error failure@(.reconstruct _) =>
          match MvHensel.raiseExponent? inp with
          | none => pure (.error failure)
          | some next =>
              match MvHensel.failure? next with
              | some failure => pure (.error failure)
              | none => liftAcceptedM tick fuel next
      | .error failure => pure (.error failure)

/-- Try each subset mask in turn, running `tick` before each: merge the probe's images
into two blocks and Hensel-lift the resulting two-factor problem.  Returns the first
certified two-factor split, `none` when every mask fails reconstruction or runs out of
primes, and an error on any other lift failure. -/
def tryGroupedM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    {cmp' : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp'] (cfg : Config) (i : Fin (n + 1))
    (target : MvPoly (n + 1) Int cmp) (probe : Probe n cmp cmp')
    (r : Rand) :
    List (List Bool) → m (Except EezError (Option (SplitResult cmp)))
  | [] => pure (.ok none)
  | mask :: rest => do
      tick
      match groupProbe probe mask with
      | none => tryGroupedM tick cfg i target probe r rest
      | some grouped =>
          match inputForProbe? cfg i target grouped with
          | .error .primesExhausted => tryGroupedM tick cfg i target probe r rest
          | .error (.invalid failure) => pure (.error ⟨.lift failure, r⟩)
          | .ok inp =>
              match ← liftAcceptedM tick cfg.doublings inp with
              | .ok cert =>
                  match cert.factors with
                  | [left, right] => pure (.ok (some (.grouped left right)))
                  | _ => pure (.error ⟨.lift .arity, r⟩)
              | .error (.reconstruct _) => tryGroupedM tick cfg i target probe r rest
              | .error failure => pure (.error ⟨.lift failure, r⟩)

/-- Recombine at a probe whose full lift failed to reconstruct, running `tick` before
each mask. -/
def tryRecombineM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    {cmp' : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp'] (cfg : Config) (i : Fin (n + 1))
    (target : MvPoly (n + 1) Int cmp) (probe : Probe n cmp cmp')
    (r : Rand) : m (Except EezError (ProbeSearch cmp)) := do
  match ← tryGroupedM tick cfg i target probe r
      (recombinationMasks probe.images.length cfg.recombLevels) with
  | .error failure => pure (.error failure)
  | .ok (some result) => pure (.ok (.found result))
  | .ok none => pure (.ok (.declined .recombine))

/-- `tryRecombineM` without a tick. -/
def tryRecombine {cmp' : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp'] (cfg : Config) (i : Fin (n + 1))
    (target : MvPoly (n + 1) Int cmp) (probe : Probe n cmp cmp')
    (r : Rand) : Except EezError (ProbeSearch cmp) :=
  Id.run (tryRecombineM (pure PUnit.unit) cfg i target probe r)

/-- Lift at one accepted probe with at least two image factors, running `tick` before
the lift; `none` when the lift fails to reconstruct, so the caller decides whether to
recombine. -/
def tryLiftM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    {cmp' : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp'] (cfg : Config) (i : Fin (n + 1))
    (target : MvPoly (n + 1) Int cmp) (probe : Probe n cmp cmp')
    (r : Rand) : m (Except EezError (Option (ProbeSearch cmp))) := do
  tick
  match inputForProbe? cfg i target probe with
  | .error .primesExhausted => pure (.ok (some (.declined .primes)))
  | .error (.invalid failure) => pure (.error ⟨.lift failure, r⟩)
  | .ok inp =>
      match ← liftAcceptedM tick cfg.doublings inp with
      | .ok cert => pure (.ok (some (.found (.atoms cert.factors))))
      | .error (.reconstruct _) => pure (.ok none)
      | .error failure => pure (.error ⟨.lift failure, r⟩)

/-- `tryLiftM` without a tick. -/
def tryLift {cmp' : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp'] (cfg : Config) (i : Fin (n + 1))
    (target : MvPoly (n + 1) Int cmp) (probe : Probe n cmp cmp')
    (r : Rand) : Except EezError (Option (ProbeSearch cmp)) :=
  Id.run (tryLiftM (pure PUnit.unit) cfg i target probe r)

/-- Lift or recombine at one accepted probe, running `tick` before the lift and before
each recombination mask. A probe with a single image factor returns `target` as
irreducible; that is sound only because `target` is primitive in `x_i` and the probe
preserved its degree in `x_i`. -/
def tryProbeM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    {cmp' : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp'] (cfg : Config) (i : Fin (n + 1))
    (target : MvPoly (n + 1) Int cmp) (probe : Probe n cmp cmp')
    (r : Rand) : m (Except EezError (ProbeSearch cmp)) :=
  if probe.images.length = 1 then
    pure (.ok (.found (.atoms [target])))
  else do
    match ← tryLiftM tick cfg i target probe r with
    | .error failure => pure (.error failure)
    | .ok (some result) => pure (.ok result)
    | .ok none => tryRecombineM tick cfg i target probe r

/-- `tryProbeM` without a tick. -/
def tryProbe {cmp' : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp'] (cfg : Config) (i : Fin (n + 1))
    (target : MvPoly (n + 1) Int cmp) (probe : Probe n cmp cmp')
    (r : Rand) : Except EezError (ProbeSearch cmp) :=
  Id.run (tryProbeM (pure PUnit.unit) cfg i target probe r)

/-- Try accepted probes in order until one yields a split, running `tick` through each.
The Boolean records whether some earlier probe failed at recombination, so that an
exhausted search reports the more specific decline. -/
def tryProbesM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    {cmp' : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp'] (cfg : Config) (i : Fin (n + 1))
    (target : MvPoly (n + 1) Int cmp) (r : Rand) : Bool →
    List (Probe n cmp cmp') → m (Except EezError (ProbeSearch cmp))
  | sawRecombine, [] =>
      if sawRecombine then pure (.ok (.declined .recombine))
      else pure (.ok (.declined .primes))
  | sawRecombine, probe :: probes => do
      match ← tryProbeM tick cfg i target probe r with
      | .error failure => pure (.error failure)
      | .ok (.found result) => pure (.ok (.found result))
      | .ok (.declined .recombine) =>
          tryProbesM tick cfg i target r true probes
      | .ok (.declined .primes) =>
          tryProbesM tick cfg i target r sawRecombine probes

/-- Combine the declines of two probe searches, keeping a recombination
failure as the more specific diagnosis; the second search runs only when the
first declined. -/
def ProbeSearch.orElseM {m : Type → Type} [Monad m] (first : ProbeSearch cmp)
    (second : Unit → m (Except EezError (ProbeSearch cmp))) :
    m (Except EezError (ProbeSearch cmp)) :=
  match first with
  | .found result => pure (.ok (.found result))
  | .declined reason => do
      match ← second () with
      | .ok (.declined .primes) => pure (.ok (.declined reason))
      | other => pure other

/-- Try the accepted probes, best first, running `tick` before each probe and each lift
step.  When the full lift at the best
probe fails to reconstruct, prime-coordinate points are probed for an image
with fewer factors before recombining there.  Small coordinates can split an
irreducible target at every shell point, and each remaining probe or
recombination grouping can then cost another failed lift; an irreducible
prime image ends the search instead.  A target whose first lift succeeds pays no
extra probes here, `primed` skips the prime points when the accepted probes
come from the prime fallback of `scoutPoints`, and neither the points of the
accepted probes nor the `tried` points are probed again. -/
def tryAcceptedM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (cfg : Config) (i : Fin (n + 1))
    (target : MvPoly (n + 1) Int cmp) (lc : Decomp n Mono.lex)
    (primed : Bool) (tried : List (Fin n → Int)) (r : Rand) :
    List (Probe n cmp Mono.lex) →
      m (Except EezError (ProbeSearch cmp) × Rand)
  | [] => pure (.ok (.declined .primes), r)
  | head :: rest =>
      if head.images.length = 1 then pure (.ok (.found (.atoms [target])), r) else do
      match ← tryLiftM tick cfg i target head r with
      | .error failure => pure (.error failure, r)
      | .ok (some (.found result)) => pure (.ok (.found result), r)
      | .ok (some (.declined reason)) =>
          pure ((← (ProbeSearch.declined reason).orElseM fun _ =>
            tryProbesM tick cfg i target r false rest), r)
      | .ok none =>
          let seen := tried ++ (head :: rest).map (·.point)
          let (better, r') ← if primed then pure (none, r) else
            scoutPrimesM tick cfg i Mono.lex target lc head.images.length seen r
          let atHead : Unit → m (Except EezError (ProbeSearch cmp)) := fun _ =>
            tryRecombineM tick cfg i target head r' >>= fun
              | .error failure => pure (.error failure)
              | .ok result => result.orElseM fun _ =>
                  tryProbesM tick cfg i target r' false rest
          let result ← match better with
            | none => atHead ()
            | some probe => do
                match ← tryProbeM tick cfg i target probe r' with
                | .error failure => pure (.error failure)
                | .ok result => result.orElseM atHead
          pure (result, r')

/-- `tryAcceptedM` without a tick. -/
def tryAccepted (cfg : Config) (i : Fin (n + 1))
    (target : MvPoly (n + 1) Int cmp) (lc : Decomp n Mono.lex)
    (primed : Bool) (tried : List (Fin n → Int)) (r : Rand)
    (probes : List (Probe n cmp Mono.lex)) :
      Except EezError (ProbeSearch cmp) × Rand :=
  Id.run (tryAcceptedM (pure PUnit.unit) cfg i target lc primed tried r probes)

/-! # Same-arity work queue -/

/-- A lower-arity failure may retain a checked partial decomposition of the
coefficient polynomial.  Public recursion always supplies it; `none` keeps
the callback usable by small route tests which deliberately stop before
building a lower answer. -/
structure LowerProgress {n : Nat}
    (cmp : Mono n → Mono n → Ordering)
    [IsMonomialOrder cmp]
    (p : MvPoly n Int cmp) where
  /-- The failure that stopped the lower-arity factorization. -/
  error : EezError
  /-- A checked, possibly coarse, decomposition of `p`, when one was built. -/
  found : Option (CheckedDecomp p)

/-- The arity-lowering factorization operation supplied by `Factor`. -/
abbrev LowerFactor (n : Nat) :=
  (p : MvPoly n Int Mono.lex) → Rand →
    Except (LowerProgress Mono.lex p) (CheckedDecomp p × Rand)

/-- Embed a lower-arity decomposition's polynomial factors, expanding their
multiplicities because the EEZ queue records multiplicity-free atoms. -/
def embedFactors (i : Fin (n + 1)) (D : Decomp n Mono.lex) :
    List (MvPoly (n + 1) Int cmp) :=
  D.factors.flatMap fun entry =>
    List.replicate entry.multiplicity
      (MvPoly.constIn (cmp := cmp) i Mono.lex entry.factor)

/-- Whether `s` has degree one in some variable `x_j` with content `1` in
`x_j`. Then `s = a · x_j + b` with `a` and `b` coprime, and a factorization
of `s` has a factor of degree zero in `x_j` dividing both, so `s` is
irreducible and needs no point search. -/
def linearPrimitive (s : MvPoly (n + 1) Int cmp) : Bool :=
  s.vars.any fun j =>
    MvPoly.degreeOf j s == 1 &&
      MvPoly.polyIsUnit (MvPoly.intContentIn j Mono.lex s)

/-- Ticked twin of `linearPrimitive`. -/
def linearPrimitiveM {m : Type → Type} [Monad m] (tick : m PUnit)
    (s : MvPoly (n + 1) Int cmp) : m Bool :=
  s.vars.anyM fun j =>
    if MvPoly.degreeOf j s == 1 then
      return MvPoly.polyIsUnit (← MvPoly.intContentInM tick j Mono.lex s)
    else pure false

/-- One EEZ step in main variable `i`: factor the leading coefficient at lower arity,
scout evaluation points, and try the accepted probes.  Returns either the final factors of
`target` or a two-factor split that still needs further work.  When no proper factor degree
is consistent with every admissible probe, `target`, which is primitive in `x_i`, is
irreducible and nothing is lifted.  A `linearPrimitive` target is returned as an atom before
any of this. -/
def splitAt (lower : LowerFactor n) (cfg : Config) (i : Fin (n + 1))
    (target : MvPoly (n + 1) Int cmp) (r : Rand) :
    Except EezError (SplitResult cmp × Rand) :=
  if linearPrimitive target then .ok (.atoms [target], r) else
  let leadingCoeff := MvHensel.lcIn i Mono.lex target
  match lower leadingCoeff r with
  | .error progress => .error progress.error
  | .ok (leadingDecomp, r') =>
      let scouting := scoutPoints cfg i Mono.lex target leadingDecomp.raw r'
      if scouting.accepted.isEmpty then
        .error ⟨.point scouting.attempts scouting.lastReject, scouting.rand⟩
      else if scouting.irreducible then .ok (.atoms [target], scouting.rand)
      else
        match tryAccepted cfg i target leadingDecomp.raw scouting.primed
            scouting.tried scouting.rand scouting.accepted with
        | (.error failure, _) => .error failure
        | (.ok (.found result), r'') => .ok (result, r'')
        | (.ok (.declined .primes), r'') =>
            .error ⟨.point scouting.attempts scouting.lastReject, r''⟩
        | (.ok (.declined .recombine), r'') =>
            .error ⟨.recombine cfg.recombLevels, r''⟩

/-- Work queue of same-arity targets.  Each target is split with `splitAt`; atoms are
finished and grouped splits are pushed back on the queue.  The `Nat` is fuel; on failure
the partial factor list, whose product is still the original component, is returned. -/
def factorQueue (lower : LowerFactor n) (cfg : Config) (i : Fin (n + 1)) :
    Nat → List (MvPoly (n + 1) Int cmp) →
      List (MvPoly (n + 1) Int cmp) → Rand →
        Except (EezProgress cmp)
          (List (MvPoly (n + 1) Int cmp) × Rand)
  | _, [], done, r => .ok (done.reverse, r)
  | 0, target :: pending, done, r =>
      .error ⟨⟨.recombine cfg.recombLevels, r⟩, 1,
        done.reverse ++ (target :: pending)⟩
  | fuel + 1, target :: pending, done, r =>
      match splitAt lower cfg i target r with
      | .error failure =>
          .error ⟨failure, 1, done.reverse ++ (target :: pending)⟩
      | .ok (.atoms factors, r') =>
          factorQueue lower cfg i fuel pending (factors.reverse ++ done) r'
      | .ok (.grouped left right, r') =>
          factorQueue lower cfg i fuel (left :: right :: pending) done r'

/-- Factor one squarefree component, recursively extracting its content in
the selected main variable and then processing grouped factors with explicit
same-arity fuel. -/
def factorSquarefree (lower : LowerFactor n) (cfg : Config)
    (s : MvPoly (n + 1) Int cmp) (r : Rand) :
    Except (EezProgress cmp) (EezResult cmp) :=
  match chooseMain s with
  | none => .error ⟨⟨.lift .arity, r⟩, 1, [s]⟩
  | some i =>
      let coefficientPart := MvPoly.contentIn i Mono.lex s
      /- `primPartIn` would recompute the content; divide by the one above. -/
      let mainPart := MvPoly.quotient s (MvPoly.constIn i Mono.lex coefficientPart)
      match lower coefficientPart r with
      | .error progress =>
          match progress.found with
          | none => .error ⟨progress.error, 1, [s]⟩
          | some coefficientDecomp =>
              let embedded := embedFactors i coefficientDecomp.raw
              if MvPoly.polyIsUnit mainPart then
                .error
                  ⟨progress.error,
                    coefficientDecomp.raw.content * mainPart.leadingCoeff,
                    embedded⟩
              else
                .error
                  ⟨progress.error, coefficientDecomp.raw.content,
                    embedded ++ [mainPart]⟩
      | .ok (coefficientDecomp, r') =>
          /- Preserve the checked lower decomposition literally.  Squarefree
          semantics imply these multiplicities are one, but the executable
          producer must not need that theorem in order to retain the product. -/
          let embedded := embedFactors i coefficientDecomp.raw
          if MvPoly.polyIsUnit mainPart then
            .ok
              ⟨coefficientDecomp.raw.content * mainPart.leadingCoeff,
                embedded, r'⟩
          else
            match factorQueue lower cfg i (2 * mainPart.totalDegree + 1)
                [mainPart] [] r' with
            | .error progress =>
                .error
                  ⟨progress.error, coefficientDecomp.raw.content,
                    embedded ++ progress.factors⟩
            | .ok (mainFactors, r'') =>
                .ok ⟨coefficientDecomp.raw.content,
                  embedded ++ mainFactors, r''⟩

/-- `factorSquarefree` with the integer content and quotient of hex-mv-gcd,
which skip the coefficient-content fold when a coefficient is a unit and the
division by a content of `1`. `factorSquarefree_eq_fast` makes it the
compiled form. -/
def factorSquarefreeFast (lower : LowerFactor n) (cfg : Config)
    (s : MvPoly (n + 1) Int cmp) (r : Rand) :
    Except (EezProgress cmp) (EezResult cmp) :=
  match chooseMain s with
  | none => .error ⟨⟨.lift .arity, r⟩, 1, [s]⟩
  | some i =>
      let coefficientPart := MvPoly.intContentIn i Mono.lex s
      let mainPart :=
        MvPoly.intQuotient s (MvPoly.constIn i Mono.lex coefficientPart)
      match lower coefficientPart r with
      | .error progress =>
          match progress.found with
          | none => .error ⟨progress.error, 1, [s]⟩
          | some coefficientDecomp =>
              let embedded := embedFactors i coefficientDecomp.raw
              if MvPoly.polyIsUnit mainPart then
                .error
                  ⟨progress.error,
                    coefficientDecomp.raw.content * mainPart.leadingCoeff,
                    embedded⟩
              else
                .error
                  ⟨progress.error, coefficientDecomp.raw.content,
                    embedded ++ [mainPart]⟩
      | .ok (coefficientDecomp, r') =>
          let embedded := embedFactors i coefficientDecomp.raw
          if MvPoly.polyIsUnit mainPart then
            .ok
              ⟨coefficientDecomp.raw.content * mainPart.leadingCoeff,
                embedded, r'⟩
          else
            match factorQueue lower cfg i (2 * mainPart.totalDegree + 1)
                [mainPart] [] r' with
            | .error progress =>
                .error
                  ⟨progress.error, coefficientDecomp.raw.content,
                    embedded ++ progress.factors⟩
            | .ok (mainFactors, r'') =>
                .ok ⟨coefficientDecomp.raw.content,
                  embedded ++ mainFactors, r''⟩

/-- `factorSquarefree` agrees with `factorSquarefreeFast`, so the compiler may run the
faster form. -/
@[csimp] theorem factorSquarefree_eq_fast :
    @factorSquarefree = @factorSquarefreeFast := by
  funext n cmp _ lower cfg s r
  unfold factorSquarefree factorSquarefreeFast
  cases chooseMain s with
  | none => rfl
  | some i =>
      dsimp only
      rw [MvPoly.intContentIn_eq]
      rw [MvPoly.intQuotient_eq]
      rfl

/-! The ticked twins below repeat the same-arity EEZ queue with a monadic
`tick` and a monadic lower-arity operation, so a caller in `CoreM` can raise
the heartbeat error inside the content gcds and the lower-arity recursion.
Each docstring names its pure twin. Their output is not proved equal to the
pure one: `Factor` replays every decomposition built from it with
`checkDecomp`. -/

/-- Ticked twin of `LowerFactor`. -/
abbrev LowerFactorM (m : Type → Type) (n : Nat) :=
  (p : MvPoly n Int Mono.lex) → Rand →
    m (Except (LowerProgress Mono.lex p) (CheckedDecomp p × Rand))

/-- Ticked twin of `splitAt`. -/
def splitAtM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (lower : LowerFactorM m n) (cfg : Config) (i : Fin (n + 1))
    (target : MvPoly (n + 1) Int cmp) (r : Rand) :
    m (Except EezError (SplitResult cmp × Rand)) := do
  tick
  if ← linearPrimitiveM tick target then return .ok (.atoms [target], r)
  let leadingCoeff := MvHensel.lcIn i Mono.lex target
  match ← lower leadingCoeff r with
  | .error progress => pure (.error progress.error)
  | .ok (leadingDecomp, r') =>
      let scouting ← scoutPointsM tick cfg i Mono.lex target leadingDecomp.raw r'
      if scouting.accepted.isEmpty then
        pure (.error ⟨.point scouting.attempts scouting.lastReject, scouting.rand⟩)
      else if scouting.irreducible then pure (.ok (.atoms [target], scouting.rand))
      else
        pure <| match ← tryAcceptedM tick cfg i target leadingDecomp.raw scouting.primed
            scouting.tried scouting.rand scouting.accepted with
        | (.error failure, _) => .error failure
        | (.ok (.found result), r'') => .ok (result, r'')
        | (.ok (.declined .primes), r'') =>
            .error ⟨.point scouting.attempts scouting.lastReject, r''⟩
        | (.ok (.declined .recombine), r'') =>
            .error ⟨.recombine cfg.recombLevels, r''⟩

/-- Ticked twin of `factorQueue`. -/
def factorQueueM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (lower : LowerFactorM m n) (cfg : Config) (i : Fin (n + 1)) :
    Nat → List (MvPoly (n + 1) Int cmp) →
      List (MvPoly (n + 1) Int cmp) → Rand →
        m (Except (EezProgress cmp)
          (List (MvPoly (n + 1) Int cmp) × Rand))
  | _, [], done, r => pure (.ok (done.reverse, r))
  | 0, target :: pending, done, r =>
      pure (.error ⟨⟨.recombine cfg.recombLevels, r⟩, 1,
        done.reverse ++ (target :: pending)⟩)
  | fuel + 1, target :: pending, done, r => do
      match ← splitAtM tick lower cfg i target r with
      | .error failure =>
          pure (.error ⟨failure, 1, done.reverse ++ (target :: pending)⟩)
      | .ok (.atoms factors, r') =>
          factorQueueM tick lower cfg i fuel pending (factors.reverse ++ done) r'
      | .ok (.grouped left right, r') =>
          factorQueueM tick lower cfg i fuel (left :: right :: pending) done r'

/-- Ticked twin of `factorSquarefreeFast`. -/
def factorSquarefreeM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m PUnit)
    (lower : LowerFactorM m n) (cfg : Config)
    (s : MvPoly (n + 1) Int cmp) (r : Rand) :
    m (Except (EezProgress cmp) (EezResult cmp)) :=
  match chooseMain s with
  | none => pure (.error ⟨⟨.lift .arity, r⟩, 1, [s]⟩)
  | some i => do
      let coefficientPart ← MvPoly.intContentInM tick i Mono.lex s
      let mainPart :=
        MvPoly.intQuotient s (MvPoly.constIn i Mono.lex coefficientPart)
      match ← lower coefficientPart r with
      | .error progress =>
          match progress.found with
          | none => pure (.error ⟨progress.error, 1, [s]⟩)
          | some coefficientDecomp =>
              let embedded := embedFactors i coefficientDecomp.raw
              if MvPoly.polyIsUnit mainPart then
                pure (.error
                  ⟨progress.error,
                    coefficientDecomp.raw.content * mainPart.leadingCoeff,
                    embedded⟩)
              else
                pure (.error
                  ⟨progress.error, coefficientDecomp.raw.content,
                    embedded ++ [mainPart]⟩)
      | .ok (coefficientDecomp, r') =>
          let embedded := embedFactors i coefficientDecomp.raw
          if MvPoly.polyIsUnit mainPart then
            pure (.ok
              ⟨coefficientDecomp.raw.content * mainPart.leadingCoeff,
                embedded, r'⟩)
          else
            match ← factorQueueM tick lower cfg i (2 * mainPart.totalDegree + 1)
                [mainPart] [] r' with
            | .error progress =>
                pure (.error
                  ⟨progress.error, coefficientDecomp.raw.content,
                    embedded ++ progress.factors⟩)
            | .ok (mainFactors, r'') =>
                pure (.ok ⟨coefficientDecomp.raw.content,
                  embedded ++ mainFactors, r''⟩)

end Hex.MvFactor
