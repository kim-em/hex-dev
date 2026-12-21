/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Assembly
public import HexGroebnerTheory.Refines.Settle.Index
public import HexGroebnerTheory.Refines.Settle.Close
public import HexGroebnerTheory.Refines.Settle.Solve
public import HexGroebnerTheory.Refines.Settle.Prims
public import HexGroebnerTheory.Refines.Final
import all HexGroebner.F4
import all HexGroebner.Symbolic
import all HexGroebner.Polynomial
import all HexGroebner.Runtime
import all HexGroebner.Monomial

@[expose] public section

/-! Stability of the final interreduction of the F4 driver.

`interreduce_stable`: from an `.interreduce` checkpoint satisfying the driver
invariant, `F4.step` is `Stable` for every flag class, and a successful step
re-establishes the driver invariant (`Final.step_interreduce`). This is the
`interreduce` field of `StepStable`.

`F4.interreduce` is composed from the merged stable steps: the minimal leading
terms (`minimal_stable`), the reducer index of the minimal basis
(`build_stable`), the tail extraction (charges only), the tail reduction on
either path, the reconstruction of the reduced members (charges and
`Polynomial.monic`), and the sort of the leading monomials (`Stable.sort`).
The batch path (`limits.batchInterreduce`) runs symbolic preprocessing of the
nonzero tails over the minimal basis (`Close.prepareWith_stable`) and one
independent reduction (`reduce_stable`); the per-tail path runs
`Polynomial.remainderWith` on every tail, symbolic preprocessing followed by
elimination without normalization (`eliminate_stable_frame`). The
preprocessing inputs hold because the minimal basis is a canonical
subsequence of the basis, indexed over an arena that the current arena
extends, and every tail is canonical (`Final.extractTail_canonical`).

No requirement is taken from a numeric limit beyond the thresholds of these
steps. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Phase
open Hex.Groebner Computation

variable {f : Flags} {context : Context}

/-- A valid arena and support scratch. -/
private def Arena (context : Context) (s : Workspace) : Prop :=
  TableValid s.table context.variables ∧ Support.SupportValid s.support

/-- The tail reduction stage: a valid arena and scratch extending an arena
over which `index` indexes the canonical minimal basis and the tails are
canonical. -/
private def Tails (context : Context) (minimal : Array BasisElement) (index : ReducerIndex)
    (inputs : Array BasisElement) (s : Workspace) : Prop :=
  Arena context s ∧ ∃ T₀, Coherent T₀ context.variables ∧ Extends T₀ s.table ∧
    Index.Indexes index T₀ context.variables minimal ∧
    (∀ g ∈ minimal, Canonical context T₀ g.polynomial) ∧
    ∀ t ∈ inputs, Canonical context T₀ t.polynomial

private theorem degree_work (T : MonomialTable) (W : Nat) :
    MonomialTable.degree { T with work := W } = MonomialTable.degree T := by
  funext id; unfold MonomialTable.degree; rfl

/-- One per-tail remainder is stable and keeps the tail stage. -/
private theorem remainder_stable (minimal inputs : Array BasisElement) (index : ReducerIndex)
    (t : BasisElement) (ht : t ∈ inputs) :
    Stable f (Tails context minimal index inputs)
      (fun L => Hex.Groebner.Polynomial.remainderWith context L index minimal t.polynomial)
      (fun _ s => Tails context minimal index inputs s) := by
  unfold Hex.Groebner.Polynomial.remainderWith
  refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · have hd := congrArg (fun v : Values => v.table.degree) hv
    simp only [values, degree_work] at hd
    simp only [hd]
  refine Stable.bind (Q := fun _ s => Tails context minimal index inputs s)
    (Stable.spend _ fun _ h => h.1) fun _ => ?_
  refine Stable.bind (Q := fun M s => Tails context minimal index inputs s ∧
      Solve.Valid context s.table M)
    ((Close.prepareWith_stable (Tails context minimal index inputs)
      fun s ⟨⟨hT, hS⟩, T₀, hC, hx, hidx, hB, hI⟩ => ?_).weaken (fun _ h => h)
      fun M s' ⟨s, ⟨_, T₀, hC, hx, hidx, hB, hI⟩, hP⟩ =>
        ⟨⟨⟨hP.table, hP.support⟩, T₀, hC, hx.trans hP.extend, hidx, hB, hI⟩, hP.valid⟩) fun M => ?_
  · exact { table := hT, support := hS, cached := Cache.Valid.empty _ _
            base := ⟨T₀, hC, hx, hidx, hB⟩
            multiples := by simp
            target := fun u hu => by
              simp only [List.mem_toArray, List.mem_singleton] at hu
              subst hu
              exact (hI t ht).extend hC.arity hx
            distinct := by simp }
  refine Stable.bind (Q := fun _ s => Tails context minimal index inputs s)
    ((eliminate_stable_frame context f M false (P := Tails context minimal index inputs)
      fun s s' ht hs h => ?_).weaken (fun _ h => h) fun _ _ h => h.1)
    fun _ => Stable.pure _ fun _ h => h
  unfold Tails Arena at h ⊢
  rw [ht, hs]
  exact h

/-- `List.mapM` of stable steps keeping an invariant is stable. -/
private theorem mapM_list {α β : Type} {I : Workspace → Prop} {g : Limits → α → Hex.Groebner.Computation β}
    (xs : List α) (h : ∀ a ∈ xs, Stable f I (fun L => g L a) (fun _ s => I s)) :
    Stable f I (fun L => xs.mapM (g L)) (fun _ s => I s) := by
  induction xs with
  | nil => exact Stable.congr (Stable.pure [] fun _ h => h) fun _ _ => by simp
  | cons a xs ih =>
    refine Stable.congr (y := fun L => g L a >>= fun b => xs.mapM (g L) >>= fun bs =>
      Pure.pure (b :: bs)) ?_ fun _ _ => List.mapM_cons
    exact Stable.bind (h a (by simp)) fun b =>
      Stable.bind (ih fun x hx => h x (by simp [hx])) fun bs => Stable.pure _ fun _ h => h

/-- `Array.mapM` of stable steps keeping an invariant is stable. -/
private theorem mapM_array {α β : Type} {I : Workspace → Prop} {g : Limits → α → Hex.Groebner.Computation β}
    (xs : Array α) (h : ∀ a ∈ xs, Stable f I (fun L => g L a) (fun _ s => I s)) :
    Stable f I (fun L => xs.mapM (g L)) (fun _ s => I s) := by
  refine Stable.congr (y := fun L => xs.toList.mapM (g L) >>= fun l => Pure.pure l.toArray)
    (Stable.bind (mapM_list xs.toList fun a ha => h a (by simpa using ha)) fun _ =>
      Stable.pure _ fun _ h => h) fun _ _ => ?_
  rw [Array.mapM_eq_mapM_toList, map_eq_pure_bind]

/-- The field inverse keeps every property of the arena and scratch. -/
private theorem inverse_frame (field : PrimeField) (a : UInt64)
    (R : MonomialTable → SupportWorkspace → Prop) :
    Stable f (fun s => R s.table s.support) (fun L => Computation.inverse field L a)
      (fun _ s => R s.table s.support) := by
  unfold Computation.inverse
  refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
  refine Stable.bind (Q := fun _ s => R s.table s.support) ?_ fun _ => Stable.pure _ fun _ h => h
  refine Stable.forIn_range (Nat.zero_le _) (fun _ _ s => R s.table s.support)
    (fun _ s => R s.table s.support) ?_ fun _ _ h => h
  intro i _ _ acc
  refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
  refine Stable.ite (fun _ => ?_) fun _ => ?_
  · refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend 1 fun _ h => h) fun _ => ?_
    refine Stable.ite (fun _ => ?_) fun _ => Stable.pure _ fun _ h => h
    exact Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend 1 fun _ h => h)
      fun _ => Stable.pure _ fun _ h => h
  · refine Stable.ite (fun _ => ?_) fun _ => Stable.pure _ fun _ h => h
    exact Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend 1 fun _ h => h)
      fun _ => Stable.pure _ fun _ h => h

/-- `Polynomial.monic` keeps every property of the arena and scratch. -/
private theorem monic_frame (p : Hex.Groebner.Polynomial)
    (R : MonomialTable → SupportWorkspace → Prop) :
    Stable f (fun s => R s.table s.support) (fun L => Hex.Groebner.Polynomial.monic context L p)
      (fun _ s => R s.table s.support) := by
  unfold Hex.Groebner.Polynomial.monic
  refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
  refine Stable.bind (inverse_frame context.field _ R) fun factor => ?_
  unfold Hex.Groebner.Polynomial.scale
  refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
  refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => ?_
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h) fun _ => ?_
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.allocate _ fun _ h => h)
    fun _ => ?_
  refine Stable.bind (Q := fun _ s => R s.table s.support) ?_ fun _ => Stable.pure _ fun _ h => h
  exact Stable.forIn_range (Nat.zero_le _) (fun _ _ s => R s.table s.support)
    (fun _ s => R s.table s.support) (fun _ _ _ _ => Stable.pure _ fun _ h => h) fun _ _ h => h

/-- The reconstruction of the reduced members and their sort, as in
`F4.interreduce`. -/
private def rebuild (context : Context) (limits : Limits) (minimal tails : Array BasisElement) :
    Hex.Groebner.Computation (Array BasisElement) := do
  let mut reduced := #[]
  for i in [:minimal.size] do
    let g := minimal[i]!
    let p := g.polynomial
    let tail := tails[i]!.polynomial
    allocate limits ((tail.size + 1) * (4 + context.field.width.bytes))
    spend limits tail.size
    let w := context.field.width
    let support := Packed.push .u32 (.emptyWithCapacity (4 * (tail.size + 1))) (p.monomial 0).toUInt64 ++
      tail.support.extract 0 (4 * tail.size)
    let coefficients := Packed.push w (.emptyWithCapacity (w.bytes * (tail.size + 1)))
      (p.coefficient context.field 0) ++ tail.coefficients.extract 0 (w.bytes * tail.size)
    let p ← Polynomial.monic context limits { support, coefficients }
    reduced := reduced.push ⟨p, g.sugar⟩
  let leading := reduced.map fun g => g.polynomial.monomial 0
  let order ← sort context limits leading
  spend limits reduced.size
  let positions := (reduced.zipIdx).foldl
    (fun (m : Std.HashMap Nat Nat) (g, i) => m.insert (g.polynomial.monomial 0) i) {}
  return order.map fun id => reduced[positions[id]!]!

/-- The reconstruction is stable over a valid arena and scratch. -/
private theorem rebuild_stable (minimal tails : Array BasisElement) :
    Stable f (Arena context) (fun L => rebuild context L minimal tails) (fun _ _ => True) := by
  unfold rebuild
  refine Stable.bind (Q := fun _ s => Arena context s) (Stable.forIn_range (Nat.zero_le _)
    (fun _ _ s => Arena context s) (fun _ s => Arena context s) (fun i _ _ acc => ?_)
    fun _ _ h => h) fun reduced => ?_
  · refine Stable.bind (Q := fun _ s => Arena context s) (Stable.allocate _ fun _ h => h) fun _ => ?_
    refine Stable.bind (Q := fun _ s => Arena context s) (Stable.spend _ fun _ h => h) fun _ => ?_
    refine Stable.bind (Q := fun _ s => Arena context s)
      (monic_frame _ fun T S => TableValid T context.variables ∧ Support.SupportValid S)
      fun _ => Stable.pure _ fun _ h => h
  refine Stable.bind (Q := fun _ s => Arena context s) (Stable.of_values fun v =>
    (Stable.sort f context _ v fun T S => TableValid T context.variables ∧
      Support.SupportValid S).weaken (fun s ⟨h, hv⟩ => ⟨hv, h.1.coherent, h⟩)
      fun _ _ h => h.2.2.2) fun _ => ?_
  exact Stable.bind (Q := fun _ _ => True) (Stable.spend _ fun _ _ => trivial)
    fun _ => Stable.pure _ fun _ _ => trivial

/-- The tail extraction stage: a valid arena, support scratch and reducer
cache; `index` indexes the minimal basis over the arena; the minimal basis
and the tails extracted so far are canonical in the arena. -/
private def Extracted (context : Context) (minimal : Array BasisElement) (index : ReducerIndex)
    (cache : ReducerCache) (inputs : Array BasisElement) (s : Workspace) : Prop :=
  Arena context s ∧ Cache.Valid s.table context.variables cache ∧
    Index.Indexes index s.table context.variables minimal ∧
    (∀ g ∈ minimal, Canonical context s.table g.polynomial) ∧
    ∀ t ∈ inputs, Canonical context s.table t.polynomial

private theorem Extracted.tails {minimal : Array BasisElement} {index : ReducerIndex}
    {cache : ReducerCache} {inputs : Array BasisElement} {s : Workspace}
    (h : Extracted context minimal index cache inputs s) :
    Tails context minimal index inputs s ∧ Cache.Valid s.table context.variables cache :=
  ⟨⟨h.1, s.table, h.1.1.coherent, Extends.refl _, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, h.2.1⟩

/-- **Final interreduction is stable** from the hypotheses of final
interreduction. -/
private theorem body_stable {F : List (Solve.Poly context)} (cp : F4.Checkpoint) :
    Stable f (fun s => Round.Ready context F s cp.basis cp.cache)
      (fun L => F4.interreduce context L cp.basis cp.cache) (fun _ _ => True) := by
  unfold F4.interreduce
  refine Stable.bind (Q := fun minimal s => Arena context s ∧
      Cache.Valid s.table context.variables cp.cache ∧
      ∀ g ∈ minimal, Canonical context s.table g.polynomial)
    ((minimal_stable (P := fun s => Round.Ready context F s cp.basis cp.cache)
      context cp.basis).weaken (fun _ h => h) fun minimal s' ⟨s, hR, hch, hm⟩ => ?_)
    fun minimal => ?_
  · obtain ⟨hsub, -, -⟩ := hm hR.table.coherent fun r hr => by
      have := hR.elements _ (Array.getElem_mem hr)
      simp only [Index.lead, getElem!_pos cp.basis r hr]
      exact this.1.ids 0 this.2
    unfold Arena
    rw [hch.table, hch.support]
    exact ⟨⟨hR.table, hR.support⟩, hR.cache, fun g hg =>
      (hR.elements g (by simpa using hsub.subset (by simpa using hg))).1⟩
  refine Stable.bind (Q := fun index s => Extracted context minimal index cp.cache #[] s)
    ((build_stable context minimal).weaken (fun _ h => h) fun index s' ⟨s, hs, hidx, hch⟩ => ?_)
    fun index => ?_
  · unfold Extracted Arena
    rw [hch.table, hch.support]
    exact ⟨hs.1, hs.2.1, hidx, hs.2.2, by simp⟩
  refine Stable.bind (Q := fun inputs s => Extracted context minimal index cp.cache inputs s)
    (Stable.forIn_array (fun _ acc s => Extracted context minimal index cp.cache acc s)
      (fun acc s => Extracted context minimal index cp.cache acc s)
      (fun pre a suf he acc => ?_) fun _ _ h => h) fun inputs => ?_
  · have ha : a ∈ minimal := by
      rw [← Array.mem_toList_iff, he]; simp
    dsimp only
    refine Stable.ite (fun hgt => ?_) fun hgt => ?_
    · refine Stable.bind (Q := fun _ s => Extracted context minimal index cp.cache acc s)
        (Stable.allocate _ fun _ h => h) fun _ => ?_
      refine Stable.bind (Q := fun _ s => Extracted context minimal index cp.cache acc s)
        (Stable.spend _ fun _ h => h) fun _ => Stable.pure _ fun s h => ?_
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun t ht => ?_⟩
      rcases Array.mem_push.mp ht with ht | rfl
      · exact h.2.2.2.2 t ht
      · have := Final.extractTail_canonical (h.2.2.2.1 a ha)
        simp only [Final.extractTail, hgt, ↓reduceIte] at this
        exact this
    · refine Stable.pure _ fun s h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun t ht => ?_⟩
      rcases Array.mem_push.mp ht with ht | rfl
      · exact h.2.2.2.2 t ht
      · exact Final.canonical_empty _
  dsimp only
  have hR : ∀ tails, Stable f (Arena context) (fun L => rebuild context L minimal tails)
      (fun _ _ => True) := rebuild_stable minimal
  refine Stable.ite_flags f.batchInterreduce (fun L hL => by rw [← hL]; rfl) (fun _ => ?_)
    fun _ => ?_
  · refine Stable.bind (Q := fun _ s => Extracted context minimal index cp.cache inputs s)
      (Stable.spend _ fun _ h => h) fun _ => ?_
    refine Stable.ite (fun _ => ?_) fun _ => ?_
    · exact Stable.bind (Q := fun _ s => Arena context s) (Stable.pure _ fun _ h => h.1)
        fun tails => hR tails
    refine Stable.bind (Q := fun M s => Arena context s ∧ Solve.Valid context s.table M)
      ((Close.prepareWith_stable (Extracted context minimal index cp.cache inputs)
        fun s h => ?_).weaken (fun _ h => h)
        fun M s' ⟨_, _, hP⟩ => ⟨⟨hP.table, hP.support⟩, hP.valid⟩) fun M => ?_
    · exact { table := h.1.1, support := h.1.2, cached := h.2.1
              base := ⟨s.table, h.1.1.coherent, Extends.refl _, h.2.2.1, h.2.2.2.1⟩
              multiples := by simp
              target := fun t ht => h.2.2.2.2 t (Array.mem_filter.mp ht).1
              distinct := by simp }
    refine Stable.bind (Q := fun _ s => Arena context s)
      ((reduce_stable context f M (P := Arena context) fun s s' ht hs h => ?_).weaken
        (fun _ h => h) fun _ _ h => h.1) fun remainders => ?_
    · unfold Arena at h ⊢
      rw [ht, hs]
      exact h
    refine Stable.bind (Q := fun _ s => Arena context s) (Stable.forIn_array
      (fun _ _ s => Arena context s) (fun _ s => Arena context s) (fun _ _ _ _ _ => ?_)
      fun _ _ h => h) fun out => ?_
    · refine Stable.bind (Q := fun _ s => Arena context s) (Stable.spend _ fun _ h => h)
        fun _ => ?_
      exact Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun _ => Stable.pure _ fun _ h => h
    exact Stable.bind (Q := fun _ s => Arena context s) (Stable.pure _ fun _ h => h)
      fun tails => hR tails
  · refine Stable.bind (Q := fun _ s => Arena context s)
      ((mapM_array inputs fun t ht => ?_).weaken (fun _ h => (Extracted.tails h).1)
        fun _ _ h => h.1) fun tails => hR tails
    exact Stable.bind (Q := fun _ s => Tails context minimal index inputs s)
      (remainder_stable minimal inputs index t ht) fun _ => Stable.pure _ fun _ h => h


/-- **The final interreduction is stable** (the `interreduce` field of
`StepStable`). From an `.interreduce` checkpoint satisfying the driver
invariant, `F4.step` (the minimal basis, its reducer index, the tail
reduction on either path, the reconstruction and the sort) is stable for every
flag class, and a successful step re-establishes the driver invariant at
`.complete` (`Final.step_interreduce`). -/
theorem interreduce_stable (generators : Array RawPolynomial) (f : Flags) (cp : F4.Checkpoint)
    (hp : cp.phase = .interreduce) :
    Stable f (Inv context generators cp) (fun L => F4.step context L generators cp)
      (fun cp' s' => Inv context generators cp' s') := by
  have base : Stable f (Inv context generators cp) (fun L => F4.step context L generators cp)
      (fun _ _ => True) := by
    refine Stable.congr (y := fun L => Computation.spend L 1 >>= fun _ =>
      F4.interreduce context L cp.basis cp.cache.trim >>= fun basis =>
        Pure.pure { cp with basis, phase := .complete, cache := .empty }) ?_ fun L _ => by
      unfold F4.step; rw [hp]
    refine Stable.bind (Q := fun _ s => Round.Ready context
        (generators.toList.map (denoteRaw context)) s cp.basis cp.cache.trim)
      (Stable.spend _ fun s h =>
        let r := Driver.Inv.to_at (s := s) hp h
        { r with cache := r.cache.trim }) fun _ => ?_
    exact Stable.bind (body_stable { cp with cache := cp.cache.trim }) fun _ =>
      Stable.pure _ fun _ _ => trivial
  refine (Stable.and_post base fun s L cp' s' hs _ hrun => ?_).weaken (fun _ h => h)
    fun _ _ h => h.2
  have hR := Driver.Inv.to_at hp hs
  obtain ⟨e, hI⟩ := Final.step_interreduce hp hR.table hR.support hR.cache hR.elements
    hR.groebner hrun
  exact Driver.Inv.of_at (congrArg F4.Checkpoint.phase e) ⟨_, hI⟩

end HexGroebnerTheory.Refines.Settle.Phase
