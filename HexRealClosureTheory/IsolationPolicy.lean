/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.IsolationPolicy
public import HexRealClosureTheory.IsolationTotal

public section

/-!
# Correctness of the selectable isolation policies

For each `Isolation.Policy` (`standard`, `bounded`, `whole`), over a real closed field:
`dispatch?_success` shows that `Policy.dispatch?` returns a route for every nonzero square-free
input, and `dispatch?_roots` that the route covers exactly the roots of the input.
`complete?_success`, `complete?_coverage` and `complete?_nodup` show that `Policy.complete?`
succeeds, emits exactly the roots of the input, and emits each root once.
`complete?_agreement` concludes that any two policies return the same root set. The proofs build
on `IsolationTotal` and the coverage results for `Route.complete`.
-/

namespace Hex.RealClosure.Isolation.Policy
open HexPolyTheory.Interpret HexRealRootsTheory HexRealRootsTheory.Tarski

variable {E : Type u} {K : Type v} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Sub E] [Mul E] [NatCast E] [Neg E] [Inv E]
variable [Field K] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
variable (φ : E → K) (hz : ∀ a, φ a = 0 ↔ a = 0)
variable (h1 : φ 1 = 1) (ha : ∀ a b, φ (a + b) = φ a + φ b)
variable (hs : ∀ a b, φ (a - b) = φ a - φ b)
variable (hm : ∀ a b, φ (a * b) = φ a * φ b)
variable (sign : E → Int) (hsign : ∀ a, sign a = (SignType.sign (φ a) : Int))
variable (hn : ∀ a, φ (-a) = -φ a) (hi : ∀ a, φ a⁻¹ = (φ a)⁻¹)
variable (hnat : ∀ n : Nat, φ (n : E) = (n : K))

omit [IsRealClosed K] in
include hz h1 ha hs hm hn hi hnat hsign in
/-- Every permitted finite policy dispatches every nonzero squarefree input.
Omitting an optimization never adds a coefficient precision requirement. -/
theorem dispatch?_success (policy : Policy) (p : DensePoly E)
    (nonzero : interpret φ hz p ≠ 0) (squarefree : Squarefree (interpret φ hz p)) :
    (policy.dispatch? sign p).isSome = true := by
  have standard := Isolation.dispatch?_success φ hz h1 ha hs hm sign hsign hn hi hnat p nonzero squarefree
  have whole := (Whole.prepare?_success φ hz h1 ha hs hm sign hsign hn hi hnat p).mpr
    ⟨nonzero, squarefree⟩
  cases policy with
  | standard => exact standard
  | whole => simpa only [dispatch?, Option.isSome_map] using whole
  | bounded =>
    unfold dispatch?
    cases bound : Bounds.find? sign p with
    | none => simpa only [Option.isSome_map] using whole
    | some b =>
      cases prepared : Bisection.Frontier.prepare? sign p (-b.value) b.value with
      | none => simp [Isolation.dispatch?, bound, prepared] at standard
      | some frontier => simp [prepared]

omit [IsRealClosed K] in
include hz h1 ha hs hm hn hi hnat hsign in
/-- If the standard dispatch `Isolation.dispatch? sign p` returns `route`, then `x` is in the
route's root set exactly when it is a root of the interpreted polynomial `p`. -/
private theorem standard_roots (p : DensePoly E) (route : Route sign p)
    (returned : Isolation.dispatch? sign p = some route) (x : K) :
    route.Roots φ hz sign x ↔ (interpret φ hz p).IsRoot x := by
  have present : (Isolation.search? sign p).isSome = true := by
    rw [Isolation.search?_isSome, returned]
    rfl
  cases searched : Isolation.search? sign p with
  | none => simp [searched] at present
  | some search =>
    have same := Option.some.inj (search.computed.symm.trans returned)
    rw [← same]
    exact search.roots φ hz h1 ha hs hm sign hsign hn hi hnat x

omit [IsStrictOrderedRing K] [IsRealClosed K] in
/-- The root set of the whole-line route built from `whole` is exactly the set of roots of the
interpreted `p`. -/
private theorem whole_roots (p : DensePoly E) (whole : Whole sign p) (x : K) :
    (Route.whole whole).Roots φ hz sign x ↔ (interpret φ hz p).IsRoot x := by
  change (interpret φ hz whole.domain.head).IsRoot x ∧
    InInterval (whole.domain.lower.map φ) (whole.domain.upper.map φ) x ↔ _
  rw [whole.bound.2.1, whole.bound.2.2.1, whole.bound.2.2.2]
  simp only [Endpoint.map, inInterval_univ, and_true]

omit [IsRealClosed K] in
include hz h1 ha hs hm hn hi hnat hsign in
/-- The actual retained route covers precisely the original polynomial's
roots for every permitted choice, including whole-line BKR alone. -/
theorem dispatch?_roots (policy : Policy) (p : DensePoly E) (route : Route sign p)
    (returned : policy.dispatch? sign p = some route) (x : K) :
    route.Roots φ hz sign x ↔ (interpret φ hz p).IsRoot x := by
  cases policy with
  | standard => exact standard_roots φ hz h1 ha hs hm sign hsign hn hi hnat p route returned x
  | whole =>
    cases prepared : Whole.prepare? sign p with
    | none => simp [dispatch?, prepared] at returned
    | some whole =>
      have same : route = .whole whole := by simpa [dispatch?, prepared] using returned.symm
      rw [same]
      exact whole_roots φ hz sign p whole x
  | bounded =>
    cases bound : Bounds.find? sign p with
    | none =>
      cases prepared : Whole.prepare? sign p with
      | none => simp [dispatch?, bound, prepared] at returned
      | some whole =>
        have same : route = .whole whole := by simpa [dispatch?, bound, prepared] using returned.symm
        rw [same]
        exact whole_roots φ hz sign p whole x
    | some b =>
      cases prepared : Bisection.Frontier.prepare? sign p (-b.value) b.value with
      | none => simp [dispatch?, bound, prepared] at returned
      | some frontier =>
        have same : route = .bounded b frontier := by
          simpa [dispatch?, bound, prepared] using returned.symm
        rw [same]
        change frontier.Roots φ hz sign x ↔ _
        rw [Bisection.Frontier.prepare?_roots φ hz sign prepared x]
        constructor
        · exact And.left
        · intro root
          obtain ⟨lower, upper⟩ := (b.roots φ hz h1 hn hs hm sign hsign p).2 x root
          exact ⟨root, by simpa only [inInterval_finite, hn] using And.intro lower upper⟩

include hz h1 ha hs hm hn hi hnat hsign in
/-- Every permitted policy returns a valid route. The bounded policy's
frontier is the single prepared bound interval. -/
theorem dispatch?_valid (policy : Policy) (p : DensePoly E) (route : Route sign p)
    (returned : policy.dispatch? sign p = some route) : route.Valid φ hz := by
  cases policy with
  | standard =>
    change Isolation.dispatch? sign p = some route at returned
    have present : (Isolation.search? sign p).isSome = true := by
      rw [Isolation.search?_isSome, returned]
      rfl
    cases searched : Isolation.search? sign p with
    | none => simp [searched] at present
    | some search =>
      have same := Option.some.inj (search.computed.symm.trans returned)
      rw [← same]
      exact search.valid φ hz h1 ha hs hm hnat hsign hn hi
  | whole =>
    cases prepared : Whole.prepare? sign p with
    | none => simp [dispatch?, prepared] at returned
    | some whole =>
      have same : route = .whole whole := by simpa [dispatch?, prepared] using returned.symm
      rw [same]
      trivial
  | bounded =>
    cases bound : Bounds.find? sign p with
    | none =>
      cases prepared : Whole.prepare? sign p with
      | none => simp [dispatch?, bound, prepared] at returned
      | some whole =>
        have same : route = .whole whole := by simpa [dispatch?, bound, prepared] using returned.symm
        rw [same]
        trivial
    | some b =>
      cases prepared : Bisection.Frontier.prepare? sign p (-b.value) b.value with
      | none => simp [dispatch?, bound, prepared] at returned
      | some frontier =>
        have same : route = .bounded b frontier := by
          simpa [dispatch?, bound, prepared] using returned.symm
        rw [same]
        exact Bisection.Frontier.prepare?_valid φ hz h1 ha hs hm sign hn hi hnat hsign prepared

variable {Ctx : Type w} [DecidableEq Ctx]

include hz h1 ha hs hm hn hi hnat hsign in
/-- Every policy completes the same lawful squarefree isolation domain,
including the policy that omits both finite optimizations. -/
theorem complete?_success (policy : Policy) (context : Ctx) (p : DensePoly E)
    (nonzero : interpret φ hz p ≠ 0) (squarefree : Squarefree (interpret φ hz p)) :
    ∃ out, policy.complete? sign context p = .ok (some out) := by
  have total := dispatch?_success φ hz h1 ha hs hm sign hsign hn hi hnat policy p nonzero squarefree
  cases policy with
  | standard =>
    obtain ⟨out, built⟩ := Isolation.complete?_success φ hz h1 ha hs hm hnat hsign hn hi
      context p nonzero squarefree
    exact ⟨out.roots, by simp [Except.map, complete?, built]⟩
  | bounded =>
    cases dispatched : dispatch? .bounded sign p with
    | none => simp [dispatched] at total
    | some route =>
      obtain ⟨out, built⟩ := route.complete_success φ hz h1 ha hs hm hnat hsign hn hi context
        (dispatch?_valid φ hz h1 ha hs hm sign hsign hn hi hnat _ p route dispatched)
      exact ⟨out, by simp [Except.map, complete?, dispatched, built]⟩
  | whole =>
    cases dispatched : dispatch? .whole sign p with
    | none => simp [dispatched] at total
    | some route =>
      obtain ⟨out, built⟩ := route.complete_success φ hz h1 ha hs hm hnat hsign hn hi context
        (dispatch?_valid φ hz h1 ha hs hm sign hsign hn hi hnat _ p route dispatched)
      exact ⟨out, by simp [Except.map, complete?, dispatched, built]⟩

include hz h1 ha hs hm hn hi hnat hsign in
/-- Actual complete outputs cover exactly the original roots, regardless
of the permitted optimization choices. No success is merely assumed by the
ordinary operation: `complete?_success` supplies it under the field laws. -/
theorem complete?_coverage (policy : Policy) (context : Ctx) (p : DensePoly E)
    (out : Output sign context) (built : policy.complete? sign context p = .ok (some out)) (x : K) :
    x ∈ out.values φ hz h1 ha hs hm hnat hsign ↔ (interpret φ hz p).IsRoot x := by
  cases policy with
  | standard =>
    cases produced : Isolation.complete? sign context p with
    | error error => simp [Except.map, complete?, produced] at built
    | ok result =>
      cases result with
      | none => simp [Except.map, complete?, produced] at built
      | some completion =>
        have same : out = completion.roots := by simpa [Except.map, complete?, produced] using built.symm
        rw [same]
        exact completion.coverage φ hz h1 ha hs hm hnat hsign hn hi x
  | bounded =>
    cases dispatched : dispatch? .bounded sign p with
    | none => simp [complete?, dispatched] at built
    | some route =>
      cases completed : route.complete context with
      | error error => simp [Except.map, complete?, dispatched, completed] at built
      | ok result =>
        have same : out = result := by simpa [Except.map, complete?, dispatched, completed] using built.symm
        rw [same]
        exact (route.complete_coverage φ hz h1 ha hs hm hnat hsign hn hi
          (dispatch?_valid φ hz h1 ha hs hm sign hsign hn hi hnat _ p route dispatched)
          completed x).trans
          (dispatch?_roots φ hz h1 ha hs hm sign hsign hn hi hnat .bounded p route dispatched x)
  | whole =>
    cases dispatched : dispatch? .whole sign p with
    | none => simp [complete?, dispatched] at built
    | some route =>
      cases completed : route.complete context with
      | error error => simp [Except.map, complete?, dispatched, completed] at built
      | ok result =>
        have same : out = result := by simpa [Except.map, complete?, dispatched, completed] using built.symm
        rw [same]
        exact (route.complete_coverage φ hz h1 ha hs hm hnat hsign hn hi
          (dispatch?_valid φ hz h1 ha hs hm sign hsign hn hi hnat _ p route dispatched)
          completed x).trans
          (dispatch?_roots φ hz h1 ha hs hm sign hsign hn hi hnat .whole p route dispatched x)

include hz h1 ha hs hm hnat hsign in
/-- If the whole-line route built from `stored` completes with output `out`, the values of `out`
are strictly increasing. -/
private theorem whole_sorted (context : Ctx) (p : DensePoly E)
    (stored : Whole sign p) (out : Output sign context)
    (built : (Route.whole stored).complete context = .ok out) :
    (out.values φ hz h1 ha hs hm hnat hsign).Pairwise (· < ·) := by
  cases produced : SignDet.Descriptor.buildRoots sign context stored.domain.head
      stored.domain.lower stored.domain.upper with
  | error error => simp [Route.complete, produced] at built
  | ok result =>
    cases result with
    | none => simp [Route.complete, produced] at built
    | some roots =>
      have same : out = ⟨roots.map .selected⟩ := by simpa [Route.complete, produced] using built.symm
      rw [same]
      simpa only [Output.values, List.map_map, Function.comp_def, Root.value] using
        SignDet.Descriptor.buildRoots_ordered φ hz h1 ha hs hm hnat hsign produced

include hz h1 ha hs hm hn hi hnat hsign in
/-- If the bisection frontier is prepared on `[-bound.value, bound.value]` and the bounded route
completes with output `out`, the values of `out` are strictly increasing. -/
private theorem bounded_sorted (context : Ctx) (p : DensePoly E)
    (bound : Bounds.Bound sign p) (frontier : Bisection.Frontier sign)
    (prepared : Bisection.Frontier.prepare? sign p (-bound.value) bound.value = some frontier)
    (out : Output sign context) (built : (Route.bounded bound frontier).complete context = .ok out) :
    (out.values φ hz h1 ha hs hm hnat hsign).Pairwise (· < ·) := by
  cases produced : completeItems context frontier.chain frontier.items with
  | error error => simp [Route.complete, produced] at built
  | ok roots =>
    have same : out = ⟨roots⟩ := by simpa [Route.complete, produced] using built.symm
    rw [same, Output.values]
    apply completeItems_sorted φ hz h1 ha hs hm hnat hsign hn hi context _ _ produced
    simp [Bisection.Frontier.prepare?_position prepared]

include hz h1 ha hs hm hn hi hnat hsign in
/-- Omitting bisection or finite bounds still lists every root in strictly
increasing order. -/
theorem complete?_sorted (policy : Policy) (context : Ctx) (p : DensePoly E)
    (out : Output sign context) (built : policy.complete? sign context p = .ok (some out)) :
    (out.values φ hz h1 ha hs hm hnat hsign).Pairwise (· < ·) := by
  cases policy with
  | standard =>
    cases produced : Isolation.complete? sign context p with
    | error error => simp [Except.map, complete?, produced] at built
    | ok result =>
      cases result with
      | none => simp [Except.map, complete?, produced] at built
      | some completion =>
        have same : out = completion.roots := by simpa [Except.map, complete?, produced] using built.symm
        rw [same]
        exact completion.sorted φ hz h1 ha hs hm hnat hsign hn hi
  | whole =>
    cases prepared : Whole.prepare? sign p with
    | none => simp [complete?, dispatch?, prepared] at built
    | some stored =>
      have completed : (Route.whole stored).complete context = .ok out := by
        cases result : (Route.whole stored).complete context <;>
          simp_all [complete?, dispatch?, Except.map]
      exact whole_sorted φ hz h1 ha hs hm sign hsign hnat context p stored out completed
  | bounded =>
    cases bound : Bounds.find? sign p with
    | none =>
      cases prepared : Whole.prepare? sign p with
      | none => simp [complete?, dispatch?, bound, prepared] at built
      | some stored =>
        have completed : (Route.whole stored).complete context = .ok out := by
          cases result : (Route.whole stored).complete context <;>
            simp_all [complete?, dispatch?, Except.map]
        exact whole_sorted φ hz h1 ha hs hm sign hsign hnat context p stored out completed
    | some b =>
      cases prepared : Bisection.Frontier.prepare? sign p (-b.value) b.value with
      | none => simp [complete?, dispatch?, bound, prepared] at built
      | some frontier =>
        have completed : (Route.bounded b frontier).complete context = .ok out := by
          cases result : (Route.bounded b frontier).complete context <;>
            simp_all [complete?, dispatch?, Except.map]
        exact bounded_sorted φ hz h1 ha hs hm sign hsign hn hi hnat context p b frontier prepared out completed

include hz h1 ha hs hm hn hi hnat hsign in
/-- Omitting bisection or finite bounds still emits every root exactly once. -/
theorem complete?_nodup (policy : Policy) (context : Ctx) (p : DensePoly E)
    (out : Output sign context) (built : policy.complete? sign context p = .ok (some out)) :
    (out.values φ hz h1 ha hs hm hnat hsign).Nodup :=
  (complete?_sorted φ hz h1 ha hs hm sign hsign hn hi hnat policy context p out built).imp ne_of_lt

include hz h1 ha hs hm hn hi hnat hsign in
/-- Changing the permitted policy preserves the exact mathematical root set. -/
theorem complete?_agreement (left right : Policy) (context : Ctx) (p : DensePoly E)
    (a b : Output sign context) (first : left.complete? sign context p = .ok (some a))
    (second : right.complete? sign context p = .ok (some b)) (x : K) :
    x ∈ a.values φ hz h1 ha hs hm hnat hsign ↔ x ∈ b.values φ hz h1 ha hs hm hnat hsign :=
  (complete?_coverage φ hz h1 ha hs hm sign hsign hn hi hnat left context p a first x).trans
    (complete?_coverage φ hz h1 ha hs hm sign hsign hn hi hnat right context p b second x).symm

/-- info: 'Hex.RealClosure.Isolation.Policy.complete?_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Policy.complete?_sorted

/-- info: 'Hex.RealClosure.Isolation.Policy.complete?_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Policy.complete?_nodup

/-- info: 'Hex.RealClosure.Isolation.Policy.complete?_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Policy.complete?_success

/-- info: 'Hex.RealClosure.Isolation.Policy.complete?_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Policy.complete?_agreement

/-- info: 'Hex.RealClosure.Isolation.Policy.dispatch?_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Policy.dispatch?_success

/-- info: 'Hex.RealClosure.Isolation.Policy.dispatch?_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Isolation.Policy.dispatch?_roots

end Hex.RealClosure.Isolation.Policy
