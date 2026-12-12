/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Prims.Table
import all HexGroebner.Runtime
import all HexGroebner.Monomial

/-!
# Stability of product slices

`Computation.products` multiplies a slice of a packed support by one interned
monomial. `products_eq` rewrites it as a loop of
`Computation.combine` calls, so that `Stable.products` follows from
`Stable.combine` and `Stable.forIn_range`: each product's requirement is that
of the arena it meets, and no bound on the grown arenas is needed.
-/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

/-- `Computation.products` as a loop of single products. -/
def productsLoop (L : Limits) (support : ByteArray) (monomial start count : Nat) :
    Computation ByteArray :=
  (modify fun s => { s with table := { s.table with work := s.statistics.work } } : Computation Unit) >>=
    fun _ => forIn [start:min (support.size / 4) (start + count)]
      (ByteArray.emptyWithCapacity ((min (support.size / 4) (start + count) - start) * 4))
      fun i out => Computation.combine L .product (slot support i) monomial >>=
        fun id => (pure (.yield (Packed.push .u32 out id.toUInt64)) : Computation (ForInStep ByteArray))

-- The step and the exit of the reference loop, written with the matchers of
-- its elaboration: with fresh matchers `reference_eq` is not closed by `rfl`.
set_option linter.auxLemma false in
private def refStep (support : ByteArray) (monomial mc mb mw : Nat) (native : Bool) (i : Nat)
    (st : Option ProductResult × MonomialTable × ByteArray) :
    Id (ForInStep (Option ProductResult × MonomialTable × ByteArray)) :=
  MonomialTable.attemptPortable.match_1 (fun _ => Id (ForInStep (Option ProductResult × MonomialTable × ByteArray)))
    (st.2.1.combineOwned .product (Packed.read .u32 support i).toNat monomial mc mb mw native).result
    (fun failure => .done (some ⟨.error failure,
      (st.2.1.combineOwned .product (Packed.read .u32 support i).toNat monomial mc mb mw native).table⟩,
      (st.2.1.combineOwned .product (Packed.read .u32 support i).toNat monomial mc mb mw native).table, st.2.2))
    (fun id => .yield (none,
      (st.2.1.combineOwned .product (Packed.read .u32 support i).toNat monomial mc mb mw native).table,
      Packed.push .u32 st.2.2 id.toUInt64))

set_option linter.auxLemma false in
private def refFinish (st : Option ProductResult × MonomialTable × ByteArray) : ProductResult :=
  Break.runK.match_1 (fun _ => Id ProductResult) st.1 (fun r => r) (fun _ => ⟨.ok st.2.2, st.2.1⟩)

private def runOf (s : Workspace) (r : ProductResult) : Except ComputeError ByteArray × Workspace :=
  match r.result with
  | .ok o => (.ok o, { s with table := r.table, statistics := { s.statistics with work := r.table.work } })
  | .error f => (.error (tableError f.error),
      { s with table := r.table, statistics := { s.statistics with work := f.work } })

private theorem reference_eq (T : MonomialTable) (support : ByteArray)
    (monomial start count mc mb mw : Nat) (native : Bool) :
    T.productsReference support monomial start count mc mb mw native =
      refFinish (forIn (m := Id) (List.range' start (min (support.size / 4) (start + count) - start))
        (none, T, ByteArray.emptyWithCapacity ((min (support.size / 4) (start + count) - start) * 4))
        (refStep support monomial mc mb mw native)) := by
  unfold MonomialTable.productsReference
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
  rfl

private theorem loop_eq (L : Limits) (support : ByteArray) (monomial A : Nat) :
    ∀ (xs : List Nat) (s : Workspace) (out : ByteArray), s.table.work = s.statistics.work →
      s.statistics.allocatedBytes = A →
      (forIn xs out fun i out => Computation.combine L .product (slot support i) monomial >>=
          fun id => (pure (.yield (Packed.push .u32 out id.toUInt64)) : Computation (ForInStep ByteArray))).run s =
        runOf s (refFinish (forIn (m := Id) xs (none, s.table, out)
          (refStep support monomial L.monomials (L.packedBytes - A) L.work L.nativeMonomials))) := by
  intro xs
  induction xs with
  | nil =>
    intro s out hs _
    obtain ⟨t, st, sp⟩ := s
    cases st
    dsimp only at hs
    subst hs
    rfl
  | cons a xs ih =>
    intro s out hs hA
    rw [List.forIn_cons, List.forIn_cons, run_bind, run_bind]
    have e : { s.table with work := s.statistics.work } = s.table := by rw [← hs]
    rw [← hA]
    simp only [Computation.combine, Computation.tableResult, ExceptT.run, ExceptT.mk, e]
    generalize hn : MonomialTable.combineOwned s.table .product (slot support a) monomial L.monomials
      (L.packedBytes - s.statistics.allocatedBytes) L.work L.nativeMonomials = next
    have hn' : MonomialTable.combineOwned s.table .product (Packed.read .u32 support a).toNat monomial
        L.monomials (L.packedBytes - s.statistics.allocatedBytes) L.work L.nativeMonomials = next := hn
    obtain ⟨res, tab⟩ := next
    cases res with
    | error f =>
      simp only [refStep, hn', pure, bind]
      rfl
    | ok id =>
      simp only [refStep, hn', pure, bind]
      have := ih { s with table := tab, statistics := { s.statistics with work := tab.work } }
        (Packed.push .u32 out id.toUInt64) rfl hA
      rw [← hA] at this
      refine this.trans ?_
      simp only [runOf]

/-- `Computation.products` is the loop `productsLoop` of single
products, on either backend. -/
theorem products_eq (L : Limits) (support : ByteArray) (monomial start count : Nat) :
    Computation.products L support monomial start count =
      productsLoop L support monomial start count := by
  funext s
  change (Computation.products L support monomial start count).run s =
    (productsLoop L support monomial start count).run s
  simp only [productsLoop, run_bind]
  have hm : (modify fun s => { s with table := { s.table with work := s.statistics.work } } :
      Computation Unit).run s = (.ok (), { s with table := { s.table with work := s.statistics.work } }) := rfl
  rw [hm]
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
  rw [loop_eq L support monomial s.statistics.allocatedBytes _
    { s with table := { s.table with work := s.statistics.work } } _ rfl rfl]
  simp only [Computation.products, ExceptT.run, ExceptT.mk, MonomialTable.productsWith_spec, reference_eq]
  generalize refFinish _ = r
  obtain ⟨res, tab⟩ := r
  cases res <;> rfl

/-- Outcome of multiplying the slice of `support` from `start` of length at
most `count` by `monomial`, in the arena `T₀` with support scratch `scratch`:
a valid extension of `T₀` with the scratch unchanged, and an output listing,
for every slice entry, the identifier of its product with `monomial`. -/
structure ProductsPost (T₀ : MonomialTable) (scratch : SupportWorkspace) (n : Nat) (support : ByteArray)
    (monomial start count : Nat) (output : ByteArray) (s : Workspace) : Prop where
  valid : TableValid s.table n
  «extends» : Extends T₀ s.table
  scratch : s.support = scratch
  synced : s.table.work = s.statistics.work
  size : output.size = 4 * (min (support.size / 4) (start + count) - start)
  products : ∀ k < min (support.size / 4) (start + count) - start,
    ProductAt s.table n support output monomial start k

private def Inv (T₀ : MonomialTable) (scratch : SupportWorkspace) (n : Nat) (support : ByteArray)
    (monomial start i : Nat) (output : ByteArray) (s : Workspace) : Prop :=
  TableValid s.table n ∧ Extends T₀ s.table ∧ s.support = scratch ∧ s.table.work = s.statistics.work ∧
    output.size = 4 * (i - start) ∧ ∀ k < i - start, ProductAt s.table n support output monomial start k

private theorem frame {α : Type} {f : Flags} {P : Workspace → Prop} {x : Limits → Computation α}
    {Q : α → Workspace → Prop} (p : Prop) (h : Stable f P x Q) :
    Stable f (fun s => P s ∧ p) x (fun a s => Q a s ∧ p) := by
  intro v
  obtain ⟨c, out, h⟩ := h v
  exact ⟨c, out, fun s hv hs L hL hc => (h s hv hs.1 L hL hc).post fun _ _ q => ⟨q, hs.2⟩⟩

private theorem same_zero (T : MonomialTable) : Table.Same T { T with work := 0 } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem same_zero' (T : MonomialTable) : Table.Same { T with work := 0 } T :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem forIn_empty {β : Type} {a b : Nat} (h : b ≤ a) (init : β)
    (g : Nat → β → Computation (ForInStep β)) : forIn [a:b] init g = pure init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size, Nat.sub_eq_zero_of_le h]

/-- **Product slices are stable.** Each product requires what `Stable.combine`
requires of the arena it meets; the outcome is that of the arena with zero
work, on either backend. -/
theorem Stable.products (f : Flags) (n : Nat) (support : ByteArray) (monomial start count : Nat)
    (v₀ : Values) :
    Stable f (fun s => values s = v₀ ∧ TableValid s.table n)
      (fun L => Computation.products L support monomial start count)
      (ProductsPost v₀.table v₀.support n support monomial start count) := by
  refine Stable.congr (y := fun L => productsLoop L support monomial start count) ?_
    (fun L _ => products_eq L support monomial start count)
  have hstart : ∀ s, values s = v₀ → TableValid s.table n →
      Inv v₀.table v₀.support n support monomial start start
        (ByteArray.emptyWithCapacity ((min (support.size / 4) (start + count) - start) * 4))
        { s with table := { s.table with work := s.statistics.work } } := by
    intro s hv hT
    subst hv
    exact ⟨(Table.same_work s.table _).valid hT, ⟨rfl, Nat.le_refl _, fun _ _ _ _ => rfl⟩, rfl, rfl,
      by simp; rfl, fun k hk => by omega⟩
  refine Stable.bind (Q := fun _ s => Inv v₀.table v₀.support n support monomial start start
      (ByteArray.emptyWithCapacity ((min (support.size / 4) (start + count) - start) * 4)) s)
    (Stable.modify _ id (fun _ => {}) (fun s _ => rfl)
      (fun s _ => ⟨by simp, by simp [packedUsage, Arena.bytes_work], by simp, by simp, by simp, by simp⟩)
      (fun s ⟨hv, hT⟩ => hstart s hv hT)) fun _ => ?_
  by_cases hab : start ≤ min (support.size / 4) (start + count)
  swap
  · refine Stable.congr (Stable.pure _ fun s hs => ?_) fun L _ => forIn_empty (by omega) _ _
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hs
    exact ⟨h1, h2, h3, h4, by rw [h5]; omega, fun k hk => by omega⟩
  refine Stable.forIn_range hab (Inv v₀.table v₀.support n support monomial start) _ ?_
    fun acc s ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩
  intro i hi hi' acc
  refine Stable.of_values fun v => ?_
  let J : Prop := TableValid v.table n ∧ Extends v₀.table v.table ∧ v.support = v₀.support ∧
    acc.size = 4 * (i - start) ∧ ∀ k < i - start, ProductAt v.table n support acc monomial start k
  refine Stable.bind (Q := fun id s => CombinePost v.table v.support n .product (slot support i) monomial id s ∧ J)
    (Stable.weaken (frame J (Stable.combine f n .product (slot support i) monomial v)) ?_ fun _ _ h => h)
    fun id => Stable.pure _ fun s ⟨hc, hJ⟩ => ?_
  · rintro s ⟨⟨h1, h2, h3, h4, h5, h6⟩, hv⟩
    subst hv
    refine ⟨⟨rfl, h1⟩, (same_zero s.table).valid h1, h2.trans (same_zero s.table).extends, h3, h5,
      fun k hk => Table.ProductAt.of_extends (h6 k hk) h1 (same_zero s.table).extends⟩
  · obtain ⟨j1, j2, j3, j4, j5⟩ := hJ
    have hk : start + (i - start) = i := by omega
    refine ⟨hc.valid, j2.trans hc.extends, hc.support.trans j3, hc.synced,
      by rw [Raw.size_push, j4]; simp only [Width.bytes]; omega, fun k hk' => ?_⟩
    have hcount := hc.valid.count
    have hlt := hc.lt
    rcases Nat.lt_or_ge k (i - start) with e | e
    · obtain ⟨p1, p2, p3, p4, p5⟩ := Table.ProductAt.of_extends (j5 k e) j1 hc.extends
      have hj4 : k * 4 + 4 ≤ acc.size := by omega
      exact ⟨p1, p2, by rw [Table.slot_push_old _ _ hj4]; exact p3, by rw [Table.slot_push_old _ _ hj4]; exact p4, p5⟩
    · have : k = i - start := by omega
      subst this
      unfold ProductAt
      rw [hk]
      have ha := hc.left
      have hb := hc.right
      have hvec := hc.eq
      have hadm := hc.admits
      rw [← Table.Extends.vec j1.arity hc.extends ha, ← Table.Extends.vec j1.arity hc.extends hb] at hvec hadm
      refine ⟨Nat.lt_of_lt_of_le ha hc.extends.count, Nat.lt_of_lt_of_le hb hc.extends.count, ?_, ?_,
        fun i => (hadm i).1 rfl⟩
      · rw [Table.slot_push_new _ j4 (by omega)]; exact hc.lt
      · rw [Table.slot_push_new _ j4 (by omega)]; exact hvec

end HexGroebnerTheory.Refines.Settle
