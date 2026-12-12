/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Index.Build
public import HexGroebnerTheory.Refines.Index.Encode
public import HexGroebnerTheory.Refines.Index.Find
public import HexGroebnerTheory.Refines.Index.Divisors
public import HexGroebnerTheory.Refines.Index.Minimal
public import HexGroebnerTheory.Refines.Index.Lookup
import all HexGroebner.Reducer
import all HexGroebnerTheory.Refines.Index.Build
import all HexGroebnerTheory.Refines.Index.Encode

@[expose] public section

/-! Correctness of the reducer index of F4 symbolic preprocessing.

`Indexes index T n basis` says the trie of `index` and, when present, its
validated packed encoding are divisibility tries (`Graph.Spec`) of the nonzero
elements of `basis` over the table `T` at arity `n`, sharing prefixes and
parents. `build_indexes` establishes it for every successful `build`;
`build_charges`, `find_answer` and `divisors_charges` show that the table is
untouched and only work (and for `build`, allocation) is charged.

For a table extending the build table, `find_answer` proves `find` sound and
complete on both the packed native lookup and the portable traversal with
priority pruning, and `divisors_answer` proves divisor enumeration sound and
complete up to equal leading monomials. `minimal_spec` (Index/Minimal.lean)
proves `Computation.minimal` returns a subsequence of minimal leading
monomials covering the basis. -/

namespace HexGroebnerTheory.Refines.Index
open Hex.Groebner

/-- `index` is a divisibility trie of the nonzero elements of `basis` over `T`,
and so is its packed encoding when present, with the packed leading field
holding the reducer's leading identifier. -/
def Indexes (index : ReducerIndex) (T : MonomialTable) (n : Nat) (basis : Array BasisElement) :
    Prop :=
  ∃ pre parent, (Graph.ofNodes index.nodes).Spec T n basis pre parent ∧
    ∀ v, index.packed = some v → (Graph.ofView v).Spec T n basis pre parent ∧ v.arity = n ∧
      ∀ a < (Graph.ofView v).size, ∀ r, (Graph.ofView v).reducer a = some r →
        Native.Trie.word v.nodes (6 * a + 5) = lead basis r

private theorem pack_charges {context : Context} {limits : Limits} {nodes : Array DivisorNode}
    {basis : Array BasisElement} {s s' : Workspace} {r : Except ComputeError (Option Native.Trie.View)}
    (h : (pack context limits nodes basis).run s = (r, s')) : Charges s s' :=
  encode_charges (by rw [← pack_eq]; exact h)

/-- `build` leaves the table unchanged and charges only work and allocation, on
every outcome. -/
theorem build_charges {context : Context} {limits : Limits} {basis : Array BasisElement}
    {s s' : Workspace} {r : Except ComputeError ReducerIndex}
    (h : (ReducerIndex.build context limits basis).run s = (r, s')) : Charges s s' := by
  rcases build_pack h with h | ⟨nodes, s₁, r', h₁, h₂⟩
  · exact h
  · exact h₁.trans (pack_charges h₂)

/-- A successful `build` yields an index of the nonzero basis elements over the
workspace table. -/
theorem build_indexes {context : Context} {limits : Limits} {basis : Array BasisElement}
    {s s' : Workspace} {index : ReducerIndex}
    (h : (ReducerIndex.build context limits basis).run s = (.ok index, s')) :
    Indexes index s.table context.variables basis := by
  obtain ⟨⟨pre, parent, hs⟩, hedges, s₁, -, hpack⟩ := build_spec h
  refine ⟨pre, parent, hs, fun v hv => ?_⟩
  rw [hv, pack_eq] at hpack
  obtain ⟨harity, hsize, hnode⟩ := encode_view hedges hpack
  refine ⟨hs.congr hsize (fun a ha => (hnode a ha).1) (fun a ha => (hnode a ha).2.1)
    (fun a ha => (hnode a ha).2.2.1), harity, fun a ha r hr => ?_⟩
  have ha' : a < index.nodes.size := hsize ▸ ha
  rw [(hnode a ha').2.2.1] at hr
  exact (hnode a ha').2.2.2 r hr

/-- `find` unfolded: the native lookup when it applies, else the portable traversal. -/
private theorem find_run (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis : Array BasisElement) (monomial : Nat) (s : Workspace) :
    let native : Native.Trie.Result := if let some view := index.packed then
      if s.table.count ≤ 4294967295 && monomial ≤ 4294967295 then
        Native.Trie.lookupPortable view s.table.width.bytes.toUInt8 s.table.count.toUInt64
          monomial.toUInt64 s.table.exponents s.table.metadata
          (min (limits.work - s.statistics.work) 32768).toUInt64
      else { status := 3 }
      else { status := 3 }
    let out := if native.status == (3 : UInt8) then
      ReducerIndex.findPortable context index basis s.table monomial s.statistics.work limits.work
      else (if native.status == (2 : UInt8) then .error (.exhausted .work) else .ok native.reducer,
        s.statistics.work + native.work)
    (ReducerIndex.find context limits index basis monomial).run s =
      (out.1, { s with statistics.work := out.2 }) := rfl

/-- `find` is sound and complete, given correct native lookups. -/
private theorem find_of {context : Context} {limits : Limits} {index : ReducerIndex}
    {basis : Array BasisElement} {monomial : Nat} {s s' : Workspace}
    {r : Except ComputeError (Option Nat)} {T : MonomialTable} {n : Nat}
    {pre : Nat → Nat → Nat} {parent : Nat → Nat}
    (hs : (Graph.ofNodes index.nodes).Spec T n basis pre parent) (hn : context.variables = n)
    (hT : Coherent T n) (hT' : Coherent s.table n) (hext : Extends T s.table)
    (hL : Leads T basis) (hm : monomial < s.table.count)
    (hlook : ∀ v, index.packed = some v → ∀ remaining : UInt64,
      let out := Native.Trie.lookupPortable v s.table.width.bytes.toUInt8 s.table.count.toUInt64
        monomial.toUInt64 s.table.exponents s.table.metadata remaining
      out.status ≠ 2 → out.status ≠ 3 → Answer s.table n basis monomial out.reducer)
    (h : (ReducerIndex.find context limits index basis monomial).run s = (r, s')) :
    Charges s s' ∧ s'.statistics.allocatedBytes = s.statistics.allocatedBytes ∧
      ∀ x, r = .ok x → Answer s.table n basis monomial x := by
  rw [find_run] at h
  simp only at h
  generalize hnat : (if let some view := index.packed then
      if s.table.count ≤ 4294967295 && monomial ≤ 4294967295 then
        Native.Trie.lookupPortable view s.table.width.bytes.toUInt8 s.table.count.toUInt64
          monomial.toUInt64 s.table.exponents s.table.metadata
          (min (limits.work - s.statistics.work) 32768).toUInt64
      else { status := 3 }
      else { status := 3 } : Native.Trie.Result) = native at h
  have hcharge : ∀ w, s.statistics.work ≤ w → s' = { s with statistics.work := w } →
      Charges s s' ∧ s'.statistics.allocatedBytes = s.statistics.allocatedBytes := by
    rintro w hw rfl
    exact ⟨⟨rfl, rfl, hw, Nat.le_refl _, rfl⟩, rfl⟩
  by_cases h3 : (native.status == (3 : UInt8)) = true
  · simp only [h3, ite_true] at h
    obtain ⟨hw, hans⟩ := findPortable_answer (prune := true) (initialWork := s.statistics.work)
      (maxWork := limits.work) hs hn hT hT' hext hL hm
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine ⟨(hcharge _ hw h2.symm).1, (hcharge _ hw h2.symm).2, fun x hx => hans x ?_⟩
    rw [h1, hx]
  · simp only [h3, Bool.false_eq_true, ite_false] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine ⟨(hcharge _ (Nat.le_add_right _ _) h2.symm).1, (hcharge _ (Nat.le_add_right _ _)
      h2.symm).2, fun x hx => ?_⟩
    have h2' : (native.status == (2 : UInt8)) = false := by
      cases h2'' : (native.status == (2 : UInt8)) with
      | false => rfl
      | true => rw [h2''] at h1; simp at h1; rw [← h1] at hx; cases hx
    simp only [h2', Bool.false_eq_true, ite_false] at h1
    rw [← h1] at hx
    cases hx
    -- the native branch was taken
    split at hnat
    · rename_i v hv
      split at hnat
      · subst hnat
        exact hlook v hv _ (by simpa using h2') (by simpa using h3)
      · subst hnat; simp at h3
    · subst hnat; simp at h3

/-- `find` on an index built over `T`, run on a coherent extension of `T`, is
sound and complete on both the packed native lookup and the portable
traversal: a result `some r` is a nonzero basis element whose leading monomial
divides the query, and `none` means no nonzero basis element's leading
monomial divides it. The table is unchanged and only work is charged. -/
theorem find_answer {context : Context} {limits : Limits} {index : ReducerIndex}
    {basis : Array BasisElement} {monomial : Nat} {s s' : Workspace}
    {r : Except ComputeError (Option Nat)} {T : MonomialTable} {n : Nat}
    (hidx : Indexes index T n basis) (hn : context.variables = n)
    (hT : Coherent T n) (hT' : Coherent s.table n) (hext : Extends T s.table)
    (hL : Leads T basis) (hm : monomial < s.table.count)
    (h : (ReducerIndex.find context limits index basis monomial).run s = (r, s')) :
    Charges s s' ∧ s'.statistics.allocatedBytes = s.statistics.allocatedBytes ∧
      ∀ x, r = .ok x → Answer s.table n basis monomial x := by
  obtain ⟨pre, parent, hs, hv⟩ := hidx
  refine find_of hs hn hT hT' hext hL hm (fun v hpv remaining h2 h3 => ?_) h
  obtain ⟨hsv, harity, hlead⟩ := hv v hpv
  exact lookup_answer hsv hlead harity hT hT' hext hL hm remaining
    (by simpa [Native.Trie.lookup] using h3) (by simpa [Native.Trie.lookup] using h2)

/-- info: 'HexGroebnerTheory.Refines.Index.find_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms find_answer

/-- info: 'HexGroebnerTheory.Refines.Index.build_indexes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms build_indexes

/-- info: 'HexGroebnerTheory.Refines.Index.build_charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms build_charges

end HexGroebnerTheory.Refines.Index