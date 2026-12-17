/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexSignDet.QueryHandle
public import HexPoly.Lcm
public import HexPoly.PseudoGcd

public section

/-!
# Simple algebraic extensions by a selected real root

This file defines `Context`, a simple extension of a predecessor field by one real root of a
defining polynomial, selected by a `SignDet.Descriptor`, and `Element`, its values stored as
predecessor-coefficient polynomials with a cached sign and a unique stored zero. Contexts are built
by `Context.adjoin` or restored by `Context.ofChecked`.

Signs of representatives are computed by `Context.signPoly`: queries are first reduced by
`Context.queryPoly`; a constant query takes its coefficient sign, and otherwise the sign comes from
the linear endpoint test of `Context.intervalSign?` (when the endpoint signs are strictly opposite
in a count-one interval, `Context.rootSide` evaluates the defining polynomial at the query's root
and, if that is nonzero, at the upper endpoint), one Sturm query in a count-one interval
(`Context.singleSign?`), or the shared BKR sign determination (`Context.signQuery`).
`Element.ofPoly` reduces by a monic clean defining polynomial (`Context.reduce`) and packs the
result by its sign. The field operations are polynomial arithmetic followed by `ofPoly`; inversion
runs an extended gcd against the defining polynomial and, only when that gcd is not a nonzero
constant, divides out the gcd of the operand and the defining polynomial
(`Element.inverseFactors`) and runs an extended gcd against the resulting cofactor
(`Element.inversePolynomial`), using the
reciprocal-once division of `Scaled`. Interpretation
and field/order laws are proved in the companion theory.
-/

namespace Hex.RealClosure.Algebraic

/-- A selected-root extension bound to the predecessor's actual operations,
sign, literal context and validated descriptor. The cleanliness predicate
belongs to that predecessor; no field laws on representatives are accepted. -/
structure Context (E : Type u) (Ctx : Type v) [Zero E] [DecidableEq E]
    [One E] [Add E] [Neg E] [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
    [DecidableEq Ctx] (coeffSign : E → Int) (parent : Ctx) where
  private mk ::
  root : SignDet.Descriptor E Ctx coeffSign parent
  handle : Option (SignDet.QueryHandle root)
  handle_checked : handle = root.prepareQueries
  rootCount : Option Int
  count_checked : rootCount = handle.map (fun h => Sturm.countPrepared h.domain)
  cleanCoeff : E → Bool
  canReduce : Bool
  reduce_checked : canReduce =
    (decide (root.raw.head.leadingCoeff = 1) && root.raw.head.toArray.all cleanCoeff)

variable {E : Type u} {Ctx : Type v} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Neg E] [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
variable [DecidableEq Ctx] {coeffSign : E → Int} {parent : Ctx}

/-- Restore context data from the original cache and reduction-policy proofs.
Every invariant of native construction is retained; no preparation is rerun. -/
def Context.ofChecked (root : SignDet.Descriptor E Ctx coeffSign parent)
    (handle : Option (SignDet.QueryHandle root)) (prepared : handle = root.prepareQueries)
    (rootCount : Option Int)
    (count : rootCount = handle.map (fun h => Sturm.countPrepared h.domain))
    (cleanCoeff : E → Bool) (canReduce : Bool)
    (reduction : canReduce =
      (decide (root.raw.head.leadingCoeff = 1) && root.raw.head.toArray.all cleanCoeff)) :
    Context E Ctx coeffSign parent :=
  ⟨root, handle, prepared, rootCount, count, cleanCoeff, canReduce, reduction⟩

/-- Restoration retains the exact `root` field. -/
@[simp] theorem Context.ofChecked_root (root : SignDet.Descriptor E Ctx coeffSign parent)
    (handle : Option (SignDet.QueryHandle root)) (prepared : handle = root.prepareQueries)
    (rootCount : Option Int)
    (count : rootCount = handle.map (fun h => Sturm.countPrepared h.domain))
    (cleanCoeff : E → Bool) (canReduce : Bool)
    (reduction : canReduce =
      (decide (root.raw.head.leadingCoeff = 1) && root.raw.head.toArray.all cleanCoeff)) :
    (ofChecked root handle prepared rootCount count cleanCoeff canReduce reduction).root =
      root := by
  unfold ofChecked
  rfl

/-- Restoration retains the exact `rootCount` field. -/
@[simp] theorem Context.ofChecked_rootCount (root : SignDet.Descriptor E Ctx coeffSign parent)
    (handle : Option (SignDet.QueryHandle root)) (prepared : handle = root.prepareQueries)
    (rootCount : Option Int)
    (count : rootCount = handle.map (fun h => Sturm.countPrepared h.domain))
    (cleanCoeff : E → Bool) (canReduce : Bool)
    (reduction : canReduce =
      (decide (root.raw.head.leadingCoeff = 1) && root.raw.head.toArray.all cleanCoeff)) :
    (ofChecked root handle prepared rootCount count cleanCoeff canReduce reduction).rootCount =
      rootCount := by
  unfold ofChecked
  rfl

/-- Restoration retains the exact `cleanCoeff` field. -/
@[simp] theorem Context.ofChecked_cleanCoeff (root : SignDet.Descriptor E Ctx coeffSign parent)
    (handle : Option (SignDet.QueryHandle root)) (prepared : handle = root.prepareQueries)
    (rootCount : Option Int)
    (count : rootCount = handle.map (fun h => Sturm.countPrepared h.domain))
    (cleanCoeff : E → Bool) (canReduce : Bool)
    (reduction : canReduce =
      (decide (root.raw.head.leadingCoeff = 1) && root.raw.head.toArray.all cleanCoeff)) :
    (ofChecked root handle prepared rootCount count cleanCoeff canReduce reduction).cleanCoeff =
      cleanCoeff := by
  unfold ofChecked
  rfl

/-- Restoration retains the exact `canReduce` field. -/
@[simp] theorem Context.ofChecked_canReduce (root : SignDet.Descriptor E Ctx coeffSign parent)
    (handle : Option (SignDet.QueryHandle root)) (prepared : handle = root.prepareQueries)
    (rootCount : Option Int)
    (count : rootCount = handle.map (fun h => Sturm.countPrepared h.domain))
    (cleanCoeff : E → Bool) (canReduce : Bool)
    (reduction : canReduce =
      (decide (root.raw.head.leadingCoeff = 1) && root.raw.head.toArray.all cleanCoeff)) :
    (ofChecked root handle prepared rootCount count cleanCoeff canReduce reduction).canReduce =
      canReduce := by
  unfold ofChecked
  rfl

/-- The optional domain observation is independent of the descriptor proof
index and retains the exact original cache. -/
theorem Context.ofChecked_domains (root : SignDet.Descriptor E Ctx coeffSign parent)
    (handle : Option (SignDet.QueryHandle root)) (prepared : handle = root.prepareQueries)
    (rootCount : Option Int)
    (count : rootCount = handle.map (fun h => Sturm.countPrepared h.domain))
    (cleanCoeff : E → Bool) (canReduce : Bool)
    (reduction : canReduce =
      (decide (root.raw.head.leadingCoeff = 1) && root.raw.head.toArray.all cleanCoeff)) :
    (ofChecked root handle prepared rootCount count cleanCoeff canReduce reduction).handle.map
      (fun h => h.domain) = handle.map (fun h => h.domain) := by
  unfold ofChecked
  rfl

/-- Reassembling checked context fields retains the complete context. -/
theorem Context.ofChecked_eq (context : Context E Ctx coeffSign parent) :
    ofChecked context.root context.handle context.handle_checked context.rootCount
      context.count_checked context.cleanCoeff context.canReduce context.reduce_checked = context := by
  unfold ofChecked
  cases context
  rfl

/-- Context equality retains the exact descriptor, optional prepared domain,
root count and reduction policy. Proof fields do not affect that equality. -/
private theorem Context.ext (left right : Context E Ctx coeffSign parent)
    (root : left.root = right.root) (handle : HEq left.handle right.handle)
    (count : left.rootCount = right.rootCount)
    (clean : left.cleanCoeff = right.cleanCoeff) (reduce : left.canReduce = right.canReduce) :
    left = right := by
  cases left
  cases right
  cases root
  have same := eq_of_heq handle
  cases same
  cases count
  cases clean
  cases reduce
  rfl

/-- Restoring the same context data at an equal descriptor index preserves
its full value, including the canonical cache invariant. -/
theorem Context.ofChecked_context (context : Context E Ctx coeffSign parent)
    (root : SignDet.Descriptor E Ctx coeffSign parent)
    (handle : Option (SignDet.QueryHandle root)) (prepared : handle = root.prepareQueries)
    (count : context.rootCount = handle.map (fun h => Sturm.countPrepared h.domain))
    (reduction : context.canReduce =
      (decide (root.raw.head.leadingCoeff = 1) && root.raw.head.toArray.all context.cleanCoeff))
    (sameRoot : root = context.root) (sameHandle : HEq handle context.handle) :
    ofChecked root handle prepared context.rootCount count context.cleanCoeff context.canReduce
      reduction = context := by
  apply Context.ext
  · exact sameRoot
  · exact sameHandle
  · rfl
  · rfl
  · rfl

/-- Construct from the shared checked descriptor and predecessor cleanliness.
Interpretation and field/order laws are companion conclusions. -/
def Context.adjoin (root : SignDet.Descriptor E Ctx coeffSign parent)
    (cleanCoeff : E → Bool) : Context E Ctx coeffSign parent :=
  let handle := root.prepareQueries
  ⟨root, handle, rfl, handle.map (fun h => Sturm.countPrepared h.domain), rfl, cleanCoeff,
    decide (root.raw.head.leadingCoeff = 1) && root.raw.head.toArray.all cleanCoeff, rfl⟩

private theorem Context.root_adjoin_proof
    (root : SignDet.Descriptor E Ctx coeffSign parent) (cleanCoeff : E → Bool) :
    (Context.adjoin root cleanCoeff).root = root := rfl

theorem Context.root_adjoin (root : SignDet.Descriptor E Ctx coeffSign parent)
    (cleanCoeff : E → Bool) : (Context.adjoin root cleanCoeff).root = root :=
  Context.root_adjoin_proof root cleanCoeff

private theorem Context.clean_adjoin_proof
    (root : SignDet.Descriptor E Ctx coeffSign parent) (cleanCoeff : E → Bool) :
    (Context.adjoin root cleanCoeff).cleanCoeff = cleanCoeff := rfl

theorem Context.clean_adjoin (root : SignDet.Descriptor E Ctx coeffSign parent)
    (cleanCoeff : E → Bool) : (Context.adjoin root cleanCoeff).cleanCoeff = cleanCoeff :=
  Context.clean_adjoin_proof root cleanCoeff

/-- Reuse the prepared root domain retained when the context was constructed.
For coefficients outside the companion's lawful interpretation, failed
preparation keeps the original producer and its diagnostic behavior. -/
@[expose] def Context.buildSigns (context : Context E Ctx coeffSign parent)
    (qs : List (DensePoly E)) : Except SignDet.BuildError (SignDet.SelectedSigns context.root qs) :=
  match context.handle with
  | some handle => handle.buildSigns qs
  | none => context.root.buildSigns qs

/-- Domain reuse changes neither the actual certificates nor query failure. -/
theorem Context.buildSigns_eq (context : Context E Ctx coeffSign parent)
    (qs : List (DensePoly E)) : context.buildSigns qs = context.root.buildSigns qs := by
  unfold buildSigns
  split
  · exact SignDet.QueryHandle.buildSigns_eq _ _
  · rfl

/-- Delegate the scalar query to the actual shared BKR producer. The explicit
internal-error branch is zero; the companion proves it unreachable under a
zero-reflecting predecessor interpretation preserving arithmetic and sign. -/
@[expose] def Context.signQuery (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) : Int :=
  if p.size ≤ 1 then coeffSign (p.coeff 0)
  else
    match context.buildSigns [p] with
    | .ok signs => signs.value
    | .error _ => 0

theorem Context.signQuery_const (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) (h : p.size ≤ 1) : context.signQuery p = coeffSign (p.coeff 0) := by
  simp only [signQuery, h, ↓reduceIte]

theorem Context.signQuery_of_success (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) (signs : SignDet.SelectedSigns context.root [p])
    (h : context.root.buildSigns [p] = .ok signs) (hsize : 1 < p.size) :
    context.signQuery p = signs.value := by
  simp [signQuery, context.buildSigns_eq, h, Nat.not_le_of_gt hsize]

/-- Compute only the sign-corrected pseudo-remainder needed by a scalar query.
The multiplier power and corrected quotient are not used by the query. -/
@[expose] def Context.queryRemainder (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) : DensePoly E :=
  let remainder := (DensePoly.pseudoDivMod p context.root.raw.head).2
  if DensePoly.pseudoExponent p context.root.raw.head % 2 = 1 ∧
      coeffSign context.root.raw.head.leadingCoeff < 0 then
    -remainder
  else remainder

/-- The direct query remainder agrees with the shared positive pseudo-division. -/
theorem Context.queryRemainder_eq (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) :
    context.queryRemainder p =
      (DensePoly.positivePseudoDiv coeffSign p context.root.raw.head).remainder := by
  unfold queryRemainder DensePoly.positivePseudoDiv DensePoly.pseudoDiv
  split <;> rfl

/-- Keep constants and already-smaller queries. For larger queries use the
shared positive pseudo-remainder; its positive scalar preserves the sign at
this root. Stored representatives and defining polynomials are unchanged. -/
@[expose] def Context.queryPoly (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) : DensePoly E :=
  if p.size ≤ 1 then p
  else if p.natDegree < context.root.raw.head.natDegree then p
  else context.queryRemainder p

/-- Constant queries retain the direct predecessor sign operation. -/
theorem Context.queryPoly_const (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) (h : p.size ≤ 1) : context.queryPoly p = p := by
  simp only [queryPoly, h, ↓reduceIte]

/-- Every actual query has degree below the unchanged defining polynomial. -/
theorem Context.queryPoly_degree (context : Context E Ctx coeffSign parent) (p : DensePoly E) :
    (context.queryPoly p).natDegree < context.root.raw.head.natDegree := by
  have hw := (SignDet.RawDescriptor.check_eq context.root.accepted).1
  simp only [SignDet.RawDescriptor.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hpos : 0 < context.root.raw.head.natDegree := hw.1.1.1.1
  have hhead : context.root.raw.head ≠ 0 := by
    intro h
    simp only [h, DensePoly.natDegree_zero, Nat.lt_irrefl] at hpos
  unfold queryPoly
  split
  · rename_i h
    rw [DensePoly.natDegree_eq_size_sub_one]
    omega
  · split
    · assumption
    · have hs := DensePoly.positivePseudoDiv_remainder_lt coeffSign p context.root.raw.head hhead
      rw [context.queryRemainder_eq]
      rw [DensePoly.natDegree_eq_size_sub_one]
      rw [DensePoly.natDegree_eq_size_sub_one] at hpos ⊢
      omega

/-- The side of a linear query's root `c` on which the selected root lies,
for a count-one interval whose finite endpoints give the query strict
opposite signs `left` and `right`. Then `c` is inside the interval, and the
squarefree defining polynomial changes sign on `(c, upper)` exactly when the
selected root lies there, so one evaluation at `c` decides the query's sign.
A zero at `c` means the selected root is `c`. -/
@[expose] def Context.rootSide (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) (upper : E) (left right : Int) : Option Int :=
  let head := context.root.raw.head
  let atRoot := coeffSign (head.eval ((0 - p.coeff 0) * (p.coeff 1)⁻¹))
  if atRoot = 0 then some 0
  else
    let atUpper := coeffSign (head.eval upper)
    if atUpper = 0 then none
    else if atRoot = atUpper then some left else some right

/-- A linear query with the same strict sign at both finite descriptor
endpoints has that sign throughout the selected interval. A zero at one
endpoint uses the other endpoint's sign. With strict opposite signs and a
count-one interval, `Context.rootSide` decides the sign. Other queries use
the shared selected-sign producer. -/
@[expose] def Context.intervalSign? (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) : Option Int :=
  if p.size = 2 then
    match context.root.raw.lower, context.root.raw.upper with
    | .finite lower, .finite upper =>
      let left := coeffSign (p.eval lower)
      let right := coeffSign (p.eval upper)
      if left = 0 then some right
      else if right = 0 then some left
      else if ¬(left = 1 ∨ left = -1) then none
      else if right = left then some left
      else if right = 0 - left ∧ context.rootCount = some 1 then
        context.rootSide p upper left right
      else none
    | _, _ => none
  else none

/-- A prepared interval containing exactly one head root needs one direct
Sturm query for a scalar sign, without a joint sign-determination table.
The root count is cached once when the immutable context is constructed. -/
@[expose] def Context.singleSign? (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) : Option Int :=
  match context.handle with
  | none => none
  | some handle =>
    if context.rootCount = some 1 then some (Sturm.queryPrepared handle.domain p) else none

/-- Selected-root signs use the bounded query without changing stored syntax.
The companion proves the preliminary pseudo-remainder preserves the sign.
Linear queries may use endpoint signs, plus one defining-polynomial
evaluation in a count-one interval. Otherwise a count-one interval uses one
prepared Sturm scalar query; other intervals retain the shared BKR producer and its
checked reduced-query certificate. -/
@[expose] def Context.signPoly (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) : Int :=
  let query := context.queryPoly p
  if query.size ≤ 1 then coeffSign (query.coeff 0) else
  match context.intervalSign? query with
  | some sign => sign
  | none =>
    match context.singleSign? query with
    | some sign => sign
    | none => context.signQuery query

theorem Context.signPoly_const (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) (h : p.size ≤ 1) : context.signPoly p = coeffSign (p.coeff 0) := by
  simp only [signPoly, context.queryPoly_const p h, h, ↓reduceIte]

theorem Context.monic_of_reduce (context : Context E Ctx coeffSign parent)
    (h : context.canReduce = true) : context.root.raw.head.leadingCoeff = 1 := by
  have hc := context.reduce_checked.symm.trans h
  by_cases hm : context.root.raw.head.leadingCoeff = 1
  · exact hm
  · simp [hm] at hc

/-- Compute and retain the exact monic remainder only for a clean definition.
Nonmonic or nonclean definitions keep the original representative. -/
@[expose] def Context.reduce (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) : DensePoly E :=
  if h : context.canReduce = true then
    (DensePoly.divModMonic p context.root.raw.head (context.monic_of_reduce h)).2
  else p

theorem Context.reduce_nonmonic (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) (h : context.root.raw.head.leadingCoeff ≠ 1) :
    context.reduce p = p := by
  have hc : context.canReduce = false := by rw [context.reduce_checked]; simp [h]
  simp only [reduce, hc, Bool.false_eq_true, ↓reduceDIte]

theorem Context.reduce_unclean (context : Context E Ctx coeffSign parent)
    (p : DensePoly E) (h : context.root.raw.head.toArray.all context.cleanCoeff = false) :
    context.reduce p = p := by
  have hc : context.canReduce = false := by rw [context.reduce_checked, h, Bool.and_false]
  simp only [reduce, hc, Bool.false_eq_true, ↓reduceDIte]

/-- A nonzero representative and its cached sign, bound to the whole immutable
context and the exact stored polynomial. Equality of stored forms is structural. -/
structure Nonzero (context : Context E Ctx coeffSign parent) where
  polynomial : DensePoly E
  sign : Int
  checked : context.signPoly polynomial = sign
  nonzero : sign ≠ 0

instance {context : Context E Ctx coeffSign parent} : DecidableEq (Nonzero context) :=
  fun a b => decidable_of_iff (a.polynomial = b.polynomial ∧ a.sign = b.sign)
    ⟨fun h => by cases a; cases b; cases h.1; cases h.2; rfl,
      fun h => ⟨congrArg Nonzero.polynomial h, congrArg Nonzero.sign h⟩⟩

/-- Nominal context ownership and a unique stored zero. Several nonzero stored
polynomials can denote one value; this carrier has no ring or field instance. -/
structure Element (context : Context E Ctx coeffSign parent) where
  private mk ::
  stored : Option (Nonzero context)

/-! Long division over the predecessor field with the divisor's leading
coefficient inverted once per division instead of once per quotient term.
Over a tower each coefficient inverse is itself an extended gcd one level
down, so this matters for the inverse path. Each operation is literally the
shared `DensePoly` operation for the coefficient division `a / b := a * (1 / b)`
(`Scaled.divMod_eq` and the theorems after it), so the shared interpretation
theorems apply unchanged. -/
namespace Scaled

/-- Coefficient division through one reciprocal, `a / b := a * (1 / b)`. -/
@[expose, reducible] def reciprocal (E : Type u) [One E] [Mul E] [Div E] : Div E :=
  ⟨fun a b => a * (1 / b)⟩

/-- Division with remainder, inverting the divisor's leading coefficient once. -/
@[expose] def divMod (p q : DensePoly E) : DensePoly E × DensePoly E :=
  if p.natDegree < q.natDegree then (0, p)
  else
    let s := (1 : E) / q.leadingCoeff
    DensePoly.divModArray p q (fun coeff => coeff * s)

/-- Remainder only, inverting the divisor's leading coefficient once. -/
@[expose] def mod (p q : DensePoly E) : DensePoly E :=
  if p.natDegree < q.natDegree then p
  else
    let s := (1 : E) / q.leadingCoeff
    DensePoly.modArray p q (fun coeff => coeff * s)

/-- Euclidean loop of `DensePoly.gcdAux` over `Scaled.mod`. -/
@[expose] def gcdAux (r₀ r₁ : DensePoly E) : Nat → DensePoly E
  | 0 => r₀
  | fuel + 1 => if r₁.isZero then r₀ else gcdAux r₁ (mod r₀ r₁) fuel

/-- The gcd of `DensePoly.gcd`, with one reciprocal per division. -/
@[expose] def gcd (p q : DensePoly E) : DensePoly E :=
  gcdAux p q (p.size + q.size + 1)

/-- One-sided extended Euclidean loop of `DensePoly.xgcdLeftAux` over
`Scaled.divMod`. -/
@[expose] def xgcdLeftAux (r₀ s₀ r₁ s₁ : DensePoly E) :
    Nat → DensePoly.XGCDLeftResult E
  | 0 => { gcd := r₀, left := s₀ }
  | fuel + 1 =>
    if r₁.isZero then { gcd := r₀, left := s₀ }
    else
      let qr := divMod r₀ r₁
      xgcdLeftAux r₁ s₁ qr.2 (s₀ - qr.1 * s₁) fuel

/-- The one-sided extended gcd of `DensePoly.xgcdLeft`, with one reciprocal
per division. -/
@[expose] def xgcdLeft (p q : DensePoly E) : DensePoly.XGCDLeftResult E :=
  xgcdLeftAux p 1 q 0 (p.size + q.size + 1)

omit [Neg E] [Inv E] [NatCast E] in
theorem divMod_eq (p q : DensePoly E) :
    divMod p q = (letI := reciprocal E; DensePoly.divMod p q) := by
  unfold divMod DensePoly.divMod
  split
  · rfl
  · rfl

omit [Add E] [Neg E] [Inv E] [NatCast E] in
theorem mod_eq (p q : DensePoly E) :
    mod p q = (divMod p q).2 := by
  unfold mod divMod
  split
  · rfl
  · exact DensePoly.modArray_eq_divModArray_snd p q _

omit [Neg E] [Inv E] [NatCast E] in
theorem gcdAux_eq (r₀ r₁ : DensePoly E) (fuel : Nat) :
    gcdAux r₀ r₁ fuel = (letI := reciprocal E; DensePoly.gcdAux r₀ r₁ fuel) := by
  induction fuel generalizing r₀ r₁ with
  | zero => rfl
  | succ fuel ih =>
    unfold gcdAux DensePoly.gcdAux
    by_cases hr : r₁.isZero = true
    · simp [hr]
    · have hf : r₁.isZero = false := by simpa using hr
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      rw [mod_eq, divMod_eq]
      exact ih _ _

omit [Neg E] [Inv E] [NatCast E] in
theorem gcd_eq (p q : DensePoly E) :
    gcd p q = (letI := reciprocal E; DensePoly.gcd p q) :=
  gcdAux_eq p q _

omit [Neg E] [Inv E] [NatCast E] in
theorem xgcdLeftAux_eq (r₀ s₀ r₁ s₁ : DensePoly E) (fuel : Nat) :
    xgcdLeftAux r₀ s₀ r₁ s₁ fuel =
      (letI := reciprocal E; DensePoly.xgcdLeftAux r₀ s₀ r₁ s₁ fuel) := by
  induction fuel generalizing r₀ s₀ r₁ s₁ with
  | zero => rfl
  | succ fuel ih =>
    unfold xgcdLeftAux DensePoly.xgcdLeftAux
    by_cases hr : r₁.isZero = true
    · simp [hr]
    · have hf : r₁.isZero = false := by simpa using hr
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      rw [divMod_eq]
      exact ih _ _ _ _

omit [Neg E] [Inv E] [NatCast E] in
theorem xgcdLeft_eq (p q : DensePoly E) :
    xgcdLeft p q = (letI := reciprocal E; DensePoly.xgcdLeft p q) :=
  xgcdLeftAux_eq p 1 q 0 _

omit [Neg E] [Inv E] [NatCast E] in
/-- The gcd returned by `Scaled.xgcdLeft` is `Scaled.gcd`. -/
theorem xgcdLeft_gcd (p q : DensePoly E) : (xgcdLeft p q).gcd = gcd p q := by
  rw [xgcdLeft_eq, gcd_eq]
  letI := reciprocal E
  exact (DensePoly.xgcdLeft_gcd_eq_xgcd p q).trans (DensePoly.xgcd_gcd_eq_gcd p q)

end Scaled

namespace Element

variable {context : Context E Ctx coeffSign parent}

@[ext] theorem ext {a b : Element context} (h : a.stored = b.stored) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq (Element context) := fun a b =>
  decidable_of_iff (a.stored = b.stored) ⟨ext, congrArg stored⟩

def zero : Element context := ⟨none⟩
instance : Zero (Element context) := ⟨zero⟩

private theorem stored_zero_proof : (0 : Element context).stored = none := rfl
theorem stored_zero : (0 : Element context).stored = none := stored_zero_proof

/-- Restore the exact stored polynomial using a proved sign in this immutable
context. The proof is erased; this constructor performs no sign query and no
normalization. Zero retains its existing separate canonical representation. -/
def restore (p : DensePoly E) (claimed : Int)
    (checked : context.signPoly p = claimed) (nonzero : claimed ≠ 0) : Element context :=
  ⟨some ⟨p, claimed, checked, nonzero⟩⟩

private theorem stored_restore_proof (p : DensePoly E) (claimed : Int)
    (checked : context.signPoly p = claimed) (nonzero : claimed ≠ 0) :
    (restore p claimed checked nonzero).stored = some ⟨p, claimed, checked, nonzero⟩ := rfl

/-- The stored fields retain the exact polynomial, sign and their context-bound proofs. -/
theorem stored_restore (p : DensePoly E) (claimed : Int)
    (checked : context.signPoly p = claimed) (nonzero : claimed ≠ 0) :
    (restore p claimed checked nonzero).stored = some ⟨p, claimed, checked, nonzero⟩ :=
  stored_restore_proof p claimed checked nonzero

/-- Restore a literal nonzero stored form after checking its cached sign in
this exact context. Certificate coefficients must retain their polynomial;
arithmetic packing continues to use `ofPoly` and its reduction policy. -/
def restore? (p : DensePoly E) (claimed : Int) : Option (Element context) :=
  if hc : context.signPoly p = claimed then
    if hn : claimed ≠ 0 then some (restore p claimed hc hn) else none
  else none

/-- Proof-directed restoration gives the same literal result as the existing
independent executable sign check. -/
theorem restore?_eq (p : DensePoly E) (claimed : Int)
    (checked : context.signPoly p = claimed) (nonzero : claimed ≠ 0) :
    restore? p claimed = some (restore p claimed checked nonzero) := by
  simp [restore?, restore, checked, nonzero]

private theorem stored_restore?_proof (p : DensePoly E) (claimed : Int)
    (hc : context.signPoly p = claimed) (hn : claimed ≠ 0) :
    (restore? (context := context) p claimed).map Element.stored =
      some (some ⟨p, claimed, hc, hn⟩) := by
  simp [restore?, restore, hc, hn]

theorem stored_restore? (p : DensePoly E) (claimed : Int)
    (hc : context.signPoly p = claimed) (hn : claimed ≠ 0) :
    (restore? (context := context) p claimed).map Element.stored =
      some (some ⟨p, claimed, hc, hn⟩) := stored_restore?_proof p claimed hc hn

/-- Every existing nonzero restores literally, including representatives that
are semantically equal but structurally different. -/
private theorem restore?_stored_proof (a : Element context) (p : Nonzero context)
    (h : a.stored = some p) : restore? p.polynomial p.sign = some a := by
  rcases a with ⟨stored⟩
  cases h
  simp [restore?, restore, p.checked, p.nonzero]

theorem restore?_stored (a : Element context) (p : Nonzero context)
    (h : a.stored = some p) : restore? p.polynomial p.sign = some a :=
  restore?_stored_proof a p h

theorem restore?_zero (p : DensePoly E) :
    restore? (context := context) p 0 = none := by
  simp [restore?]

theorem restore?_stale (p : DensePoly E) (claimed : Int)
    (h : context.signPoly p ≠ claimed) :
    restore? (context := context) p claimed = none := by
  simp [restore?, h]

/-- Reduction is part of this zero test, so packing retains its computed
remainder and caches the one selected-root query result. -/
def ofPoly (p : DensePoly E) : Element context :=
  let kept := context.reduce p
  let s := context.signPoly kept
  if h : s = 0 then ⟨none⟩ else ⟨some ⟨kept, s, rfl, h⟩⟩

private theorem stored_ofPoly_proof (p : DensePoly E) :
    (ofPoly (context := context) p).stored =
      if h : context.signPoly (context.reduce p) = 0 then none
      else some ⟨context.reduce p, context.signPoly (context.reduce p), rfl, h⟩ := by
  by_cases h : context.signPoly (context.reduce p) = 0 <;> simp only [ofPoly, h, ↓reduceDIte]

theorem stored_ofPoly (p : DensePoly E) :
    (ofPoly (context := context) p).stored =
      if h : context.signPoly (context.reduce p) = 0 then none
      else some ⟨context.reduce p, context.signPoly (context.reduce p), rfl, h⟩ :=
  stored_ofPoly_proof p

private theorem ofPoly_restore_proof (p : DensePoly E) (claimed : Int)
    (checked : context.signPoly (context.reduce p) = claimed) (nonzero : claimed ≠ 0) :
    ofPoly p = restore (context.reduce p) claimed checked nonzero := by
  apply ext
  simp [stored_ofPoly, restore, checked, nonzero]

/-- A proved sign of the actual retained remainder identifies packing with
proof-directed restoration. Kernel checking can reuse that scalar fact. -/
theorem ofPoly_restore (p : DensePoly E) (claimed : Int)
    (checked : context.signPoly (context.reduce p) = claimed) (nonzero : claimed ≠ 0) :
    ofPoly p = restore (context.reduce p) claimed checked nonzero :=
  ofPoly_restore_proof p claimed checked nonzero

/-- A proved zero sign of the actual retained remainder identifies the
canonical zero branch of packing. -/
theorem ofPoly_eq_zero (p : DensePoly E)
    (checked : context.signPoly (context.reduce p) = 0) :
    ofPoly (context := context) p = 0 := by
  apply ext
  simp [stored_ofPoly, checked, stored_zero]

@[expose] def polynomial (a : Element context) : DensePoly E :=
  match a.stored with
  | none => 0
  | some p => p.polynomial

/-- A polynomial whose coefficients are recursively clean. -/
@[expose] def isClean (a : Element context) : Bool :=
  a.polynomial.toArray.all context.cleanCoeff

/-- Explicit inclusion of a coefficient from this extension's predecessor. -/
@[expose] def ofCoeff (a : E) : Element context := ofPoly (DensePoly.C a)

/-- Cached signs avoid querying a stored nonzero polynomial again. -/
@[expose] def sign (a : Element context) : Int :=
  match a.stored with
  | none => 0
  | some p => p.sign

theorem polynomial_zero : (0 : Element context).polynomial = 0 := by
  simp only [polynomial, stored_zero]

theorem sign_zero : (0 : Element context).sign = 0 := by
  simp only [sign, stored_zero]

private theorem restore_polynomial_proof (p : DensePoly E) (claimed : Int)
    (checked : context.signPoly p = claimed) (nonzero : claimed ≠ 0) :
    (restore p claimed checked nonzero).polynomial = p := rfl

/-- Restoration retains the supplied representative, even when a monic
remainder would have a different literal form. -/
theorem restore_polynomial (p : DensePoly E) (claimed : Int)
    (checked : context.signPoly p = claimed) (nonzero : claimed ≠ 0) :
    (restore p claimed checked nonzero).polynomial = p :=
  restore_polynomial_proof p claimed checked nonzero

private theorem restore_sign_proof (p : DensePoly E) (claimed : Int)
    (checked : context.signPoly p = claimed) (nonzero : claimed ≠ 0) :
    (restore p claimed checked nonzero).sign = claimed := rfl

/-- Reading a proved restored sign performs no selected-root query. -/
theorem restore_sign (p : DensePoly E) (claimed : Int)
    (checked : context.signPoly p = claimed) (nonzero : claimed ≠ 0) :
    (restore p claimed checked nonzero).sign = claimed :=
  restore_sign_proof p claimed checked nonzero

theorem sign_eq_zero (a : Element context) : a.sign = 0 ↔ a = 0 := by
  constructor
  · intro hs
    cases h : a.stored with
    | none => apply ext; rw [stored_zero]; exact h
    | some p =>
      have hp : p.sign = 0 := by simpa only [sign, h] using hs
      exact False.elim (p.nonzero hp)
  · intro ha
    rw [ha]
    simp [sign, stored_zero]

@[expose] def add (a b : Element context) : Element context := ofPoly (a.polynomial + b.polynomial)
/-- Negation packs `0 - a.polynomial`, so it calls `Context.signPoly` on the
representative returned by `Context.reduce`: `coeffSign` has no required compatibility
with subtraction, so the cached sign of `a` determines neither the sign nor the
zero status of the negated representative. -/
@[expose] def neg (a : Element context) : Element context := ofPoly (0 - a.polynomial)
@[expose] def sub (a b : Element context) : Element context := ofPoly (a.polynomial - b.polynomial)
@[expose] def mul (a b : Element context) : Element context := ofPoly (a.polynomial * b.polynomial)

/-- The local gcd and complementary factor for a defining polynomial and
an operand. Coefficient operations are parameters of this computation; each
division inverts the divisor's leading coefficient once (`Scaled`). A constant
gcd leaves the defining polynomial as the complementary factor, without a
division. -/
@[expose] def inverseFactors (head p : DensePoly E) : DensePoly E × DensePoly E :=
  let g := DensePoly.monicize (Scaled.gcd head p)
  if g.size = 1 then (g, head) else (g, (Scaled.divMod head g).1)

/-- The actual local gcd and its complementary factor in the definition. -/
@[expose] def inverseFactor (a : Element context) : DensePoly E × DensePoly E :=
  inverseFactors context.root.raw.head a.polynomial

/-- Run the one-sided extended gcd against the defining polynomial first. When its
gcd is a nonzero constant, scale the Bézout coefficient by the reciprocal of that
constant; for every other gcd, split locally by the actual gcd (`inverseFactors`) and
scale the one-sided Bézout coefficient for the complementary factor. Under the
interpretation hypotheses of the companion theorem, for an operand that is nonzero at
the selected root, the value is that of the split-first computation. The representative
is the same whenever the direct gcd has size one exactly when the monicized gcd in
`inverseFactors` does, which holds for lawful coefficient operations. -/
@[expose] def inversePolynomial (head p : DensePoly E) : DensePoly E :=
  let direct := Scaled.xgcdLeft p head
  if direct.gcd.size = 1 then DensePoly.scale direct.gcd.leadingCoeff⁻¹ direct.left
  else
    let eg := Scaled.xgcdLeft p (inverseFactors head p).2
    DensePoly.scale eg.gcd.leadingCoeff⁻¹ eg.left

/-- The inverse polynomial for this operand and its exact defining head. -/
@[expose] def inverseCandidate (a : Element context) : DensePoly E :=
  inversePolynomial context.root.raw.head a.polynomial

@[expose] def inv (a : Element context) : Element context :=
  match a.stored with
  | none => 0
  | some _ => ofPoly a.inverseCandidate

instance : One (Element context) := ⟨ofPoly 1⟩
instance : Add (Element context) := ⟨add⟩
instance : Neg (Element context) := ⟨neg⟩
instance : Sub (Element context) := ⟨sub⟩
instance : Mul (Element context) := ⟨mul⟩
instance : Inv (Element context) := ⟨inv⟩
instance : Div (Element context) := ⟨fun a b => a * b⁻¹⟩
instance : NatCast (Element context) := ⟨fun n => ofPoly (DensePoly.C n)⟩
instance (n : Nat) : OfNat (Element context) (n + 2) := ⟨NatCast.natCast (n + 2)⟩

@[expose] def equal (a b : Element context) : Bool := decide ((a - b).sign = 0)

@[expose] def compare (a b : Element context) : Ordering :=
  let s := (a - b).sign
  if s < 0 then .lt else if s = 0 then .eq else .gt

@[expose] def inv? (a : Element context) : Option (Element context) :=
  if a = 0 then none else some a⁻¹

theorem inv?_isNone (a : Element context) : a.inv?.isNone = true ↔ a = 0 := by
  simp [inv?]

end Element
end Hex.RealClosure.Algebraic

/-- info: 'Hex.RealClosure.Algebraic.Element.sign_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Algebraic.Element.sign_eq_zero

/-- info: 'Hex.RealClosure.Algebraic.Context.queryPoly_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Algebraic.Context.queryPoly_degree
