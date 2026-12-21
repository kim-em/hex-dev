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
validated packed encoding are divisibility tries (`Graph.Spec`) of `basis` over
the table `T` at arity `n`, sharing prefixes and parents. `build_indexes`
establishes it for every successful `build`, and `Indexes.restrict` carries it
from a basis whose retired elements are zero to the whole basis;
`build_charges`, `find_answer` and `divisors_charges` show that the table is
untouched and only work (and for `build`, allocation) is charged.

For a table extending the build table, `find_answer` proves `find` sound and
complete on both the packed native lookup and the portable traversal with
priority pruning, and `divisors_answer` proves divisor enumeration sound and
complete up to divisibility of leading monomials. `minimal_spec` (Index/Minimal.lean)
proves `Computation.minimal` returns a subsequence of minimal leading
monomials covering the basis. -/

namespace HexGroebnerTheory.Refines.Index
open Hex.Groebner

/-- `index` is a divisibility trie of `basis` over `T` (`Graph.Spec`), and so
is its packed encoding when present, with the packed leading field
holding the reducer's leading identifier and each node's edges sorted by
exponent. -/
def Indexes (index : ReducerIndex) (T : MonomialTable) (n : Nat) (basis : Array BasisElement) :
    Prop :=
  ∃ pre parent, (Graph.ofNodes index.nodes).Spec T n basis pre parent ∧
    ∀ v, index.packed = some v → (Graph.ofView v).Spec T n basis pre parent ∧ v.arity = n ∧
      (∀ a < (Graph.ofView v).size, ∀ r, (Graph.ofView v).reducer a = some r →
        Native.Trie.word v.nodes (6 * a + 5) = lead basis r) ∧
      ∀ a < (Graph.ofView v).size, ((Graph.ofView v).edges a).Pairwise fun e f => e.1 ≤ f.1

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
  refine ⟨hs.congr hsize (fun a ha => (hnode a ha).1)
    (fun a ha => (hnode a ha).2.1 ▸ List.mergeSort_perm _ _)
    (fun a ha => (hnode a ha).2.2.1), harity, fun a ha r hr => ?_, fun a ha => ?_⟩
  · have ha' : a < index.nodes.size := hsize ▸ ha
    rw [(hnode a ha').2.2.1] at hr
    exact (hnode a ha').2.2.2 r hr
  · have ha' : a < index.nodes.size := hsize ▸ ha
    rw [(hnode a ha').2.1]
    exact (List.pairwise_mergeSort (le := Encode.byExponent)
      (fun a b c hab hbc => by simp only [Encode.byExponent, decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Encode.byExponent, Bool.or_eq_true, decide_eq_true_eq]; omega)
      _).imp fun h => by simpa [Encode.byExponent] using h

/-- `sub` agrees with `basis` on its nonzero elements, and the leading monomial
of every nonzero element of `basis` is a multiple, over `T` at arity `n`, of the
leading monomial of a nonzero element of `sub`. -/
structure Restricts (T : MonomialTable) (n : Nat) (sub basis : Array BasisElement) : Prop where
  agree : ∀ r, Nonzero sub r → r < basis.size ∧ basis[r]! = sub[r]!
  cover : ∀ r, Nonzero basis r → ∃ k, Nonzero sub k ∧
    ∀ i < n, (T.exponent (lead sub k) i).toNat ≤ (T.exponent (lead basis r) i).toNat

theorem Restricts.nonzero {T : MonomialTable} {n : Nat} {sub basis : Array BasisElement}
    (h : Restricts T n sub basis) {r : Nat} (hr : Nonzero sub r) :
    Nonzero basis r ∧ lead basis r = lead sub r := by
  obtain ⟨hlt, he⟩ := h.agree r hr
  refine ⟨⟨hlt, ?_⟩, ?_⟩
  · rw [he]; exact hr.2
  · unfold lead; rw [he]

/-- Every basis restricts itself. -/
theorem Restricts.refl (T : MonomialTable) (n : Nat) (basis : Array BasisElement) :
    Restricts T n basis basis where
  agree r hr := ⟨hr.1, rfl⟩
  cover r hr := ⟨r, hr, fun _ _ => Nat.le_refl _⟩

/-- A divisibility trie of `sub` is one of every basis that `sub` restricts. -/
theorem Graph.Spec.restrict {G : Graph} {T : MonomialTable} {n : Nat}
    {sub basis : Array BasisElement} {pre : Nat → Nat → Nat} {parent : Nat → Nat}
    (hs : G.Spec T n sub pre parent) (h : Restricts T n sub basis) :
    G.Spec T n basis pre parent where
  pos := hs.pos
  root := hs.root
  depth := hs.depth
  child := hs.child
  nodup := hs.nodup
  parent := hs.parent
  reducer a ha r hr := by
    obtain ⟨hd, hnz, hpre⟩ := hs.reducer a ha r hr
    obtain ⟨hnz', he⟩ := h.nonzero hnz
    exact ⟨hd, hnz', by rw [he]; exact hpre⟩
  complete r hr := by
    obtain ⟨k, hk, hle⟩ := h.cover r hr
    obtain ⟨a, ha, hd, hsome, hpre⟩ := hs.complete k hk
    exact ⟨a, ha, hd, hsome, fun i hi => (hpre i hi).trans (hle i hi)⟩

/-- An index of `sub` indexes every basis that `sub` restricts. -/
theorem Indexes.restrict {index : ReducerIndex} {T : MonomialTable} {n : Nat}
    {sub basis : Array BasisElement} (hidx : Indexes index T n sub) (h : Restricts T n sub basis) :
    Indexes index T n basis := by
  obtain ⟨pre, parent, hs, hv⟩ := hidx
  refine ⟨pre, parent, hs.restrict h, fun v hpv => ?_⟩
  obtain ⟨hsv, harity, hlead, hsort⟩ := hv v hpv
  refine ⟨hsv.restrict h, harity, fun a ha r hr => ?_, hsort⟩
  rw [hlead a ha r hr, (h.nonzero (hsv.reducer a ha r hr).2.1).2]

/-- A nonzero seed of `seed` is the key of a correct choice: the leaf it names
holds a nonzero basis element whose leading monomial divides the query. -/
theorem seed_answer {context : Context} {index : ReducerIndex} {basis : Array BasisElement}
    {T T' : MonomialTable} {n m hint : Nat} (hidx : Indexes index T n basis)
    (hT' : Coherent T' n) (hext : Extends T T') (hL : Leads T basis) (hm : m < T'.count)
    (h0 : (index.seed context T' m hint).1 ≠ 0) :
    Answer T' n basis m (some ((index.seed context T' m hint).1.toNat - 1)) := by
  obtain ⟨pre, parent, -, hv⟩ := hidx
  revert h0
  unfold ReducerIndex.seed
  split
  · intro h; exact absurd rfl h
  rename_i v hpv
  obtain ⟨hsv, -, hlead, -⟩ := hv v hpv
  split
  · intro h; exact absurd rfl h
  generalize (Packed.read .u32 index.leaves (hint - 1)).toNat = node
  dsimp only
  split
  · intro h; exact absurd rfl h
  rename_i hnode
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_not] at hnode
  obtain ⟨hx, hkey⟩ := hnode
  split
  · rename_i hdiv
    intro _
    have hk : hint < 2 ^ 64 := hkey ▸ Nat.lt_trans (Bytes.read_lt _ 4 _) (by norm_num)
    have hne : Native.Trie.word v.nodes (6 * node + 3) ≠ 0 := by
      intro hz
      rw [hz] at hkey
      subst hkey
      simp_all
    have hh : hint ≠ 0 := hkey ▸ hne
    have hr : (Graph.ofView v).reducer node = some (hint - 1) := by
      simp only [Graph.ofView, hkey, hh, ite_false]
    have hx' : node < (Graph.ofView v).size := by simp only [Graph.ofView]; omega
    simp only [UInt64.toNat_ofNat_of_lt' hk]
    refine ⟨(hsv.reducer node hx' _ hr).2.1, ?_⟩
    have hlt := hsv.lead_lt hext hL hx' hr
    rw [← hlead node hx' _ hr] at hlt ⊢
    exact (divides_iff hT' hlt hm).mp hdiv
  · intro h; exact absurd rfl h

/-- `find` unfolded: the seed charge, then the native lookup when it applies,
else the portable traversal. -/
private theorem find_run (context : Context) (limits : Limits) (index : ReducerIndex)
    (basis : Array BasisElement) (monomial hint : Nat) (s : Workspace) :
    let sd := index.seed context s.table monomial hint
    let work := s.statistics.work + sd.2
    let native : Native.Trie.Result := if sd.1 != 0 then { reducer := some (sd.1.toNat - 1), status := 1 }
      else if let some view := index.packed then
      if s.table.count ≤ 4294967295 && monomial ≤ 4294967295 then
        Native.Trie.lookupFromPortable view s.table.width.bytes.toUInt8 s.table.count.toUInt64
          monomial.toUInt64 s.table.exponents s.table.metadata
          (min (limits.work - work) 32768).toUInt64 0 0 0
      else { status := 3 }
      else { status := 3 }
    let out := if native.status == (3 : UInt8) then
      ReducerIndex.findPortable context index basis s.table monomial work limits.work
      else (if native.status == (2 : UInt8) then .error (.exhausted .work) else .ok native.reducer,
        work + native.work)
    (ReducerIndex.find context limits index basis monomial hint).run s =
      if sd.2 != 0 && s.statistics.work + sd.2 > limits.work then (.error (.exhausted .work), s)
      else (out.1, { s with statistics.work := out.2 }) := rfl

/-- `find` is sound and complete, given correct native lookups. -/
private theorem find_of {context : Context} {limits : Limits} {index : ReducerIndex}
    {basis : Array BasisElement} {monomial hint : Nat} {s s' : Workspace}
    {r : Except ComputeError (Option Nat)} {T : MonomialTable} {n : Nat}
    {pre : Nat → Nat → Nat} {parent : Nat → Nat}
    (hs : (Graph.ofNodes index.nodes).Spec T n basis pre parent) (hn : context.variables = n)
    (hT : Coherent T n) (hT' : Coherent s.table n) (hext : Extends T s.table)
    (hL : Leads T basis) (hm : monomial < s.table.count)
    (hseed : (index.seed context s.table monomial hint).1 ≠ 0 →
      Answer s.table n basis monomial (some ((index.seed context s.table monomial hint).1.toNat - 1)))
    (hlook : ∀ v, index.packed = some v → ∀ remaining : UInt64,
      let out := Native.Trie.lookupFromPortable v s.table.width.bytes.toUInt8 s.table.count.toUInt64
        monomial.toUInt64 s.table.exponents s.table.metadata remaining 0 0 0
      out.status ≠ 2 → out.status ≠ 3 → Answer s.table n basis monomial out.reducer)
    (h : (ReducerIndex.find context limits index basis monomial hint).run s = (r, s')) :
    Charges s s' ∧ s'.statistics.allocatedBytes = s.statistics.allocatedBytes ∧
      ∀ x, r = .ok x → Answer s.table n basis monomial x := by
  rw [find_run] at h
  simp only at h
  have hcharge : ∀ w, s.statistics.work ≤ w → s' = { s with statistics.work := w } →
      Charges s s' ∧ s'.statistics.allocatedBytes = s.statistics.allocatedBytes := by
    rintro w hw rfl
    exact ⟨⟨rfl, rfl, hw, Nat.le_refl _, rfl⟩, rfl⟩
  split at h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    subst h1 h2
    exact ⟨⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩, rfl, fun _ hx => by cases hx⟩
  generalize hsd : index.seed context s.table monomial hint = sd at h hseed
  generalize hnat : (if sd.1 != 0 then { reducer := some (sd.1.toNat - 1), status := 1 }
      else if let some view := index.packed then
      if s.table.count ≤ 4294967295 && monomial ≤ 4294967295 then
        Native.Trie.lookupFromPortable view s.table.width.bytes.toUInt8 s.table.count.toUInt64
          monomial.toUInt64 s.table.exponents s.table.metadata
          (min (limits.work - (s.statistics.work + sd.2)) 32768).toUInt64 0 0 0
      else { status := 3 }
      else { status := 3 } : Native.Trie.Result) = native at h
  have hw0 : s.statistics.work ≤ s.statistics.work + sd.2 := Nat.le_add_right _ _
  by_cases h3 : (native.status == (3 : UInt8)) = true
  · simp only [h3, ite_true] at h
    obtain ⟨hw, hans⟩ := findPortable_answer (prune := true)
      (initialWork := s.statistics.work + sd.2)
      (maxWork := limits.work) hs hn hT hT' hext hL hm
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine ⟨(hcharge _ (hw0.trans hw) h2.symm).1, (hcharge _ (hw0.trans hw) h2.symm).2,
      fun x hx => hans x ?_⟩
    rw [h1, hx]
  · simp only [h3, Bool.false_eq_true, ite_false] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hw : s.statistics.work ≤ s.statistics.work + sd.2 + native.work :=
      hw0.trans (Nat.le_add_right _ _)
    refine ⟨(hcharge _ hw h2.symm).1, (hcharge _ hw h2.symm).2, fun x hx => ?_⟩
    have h2' : (native.status == (2 : UInt8)) = false := by
      cases h2'' : (native.status == (2 : UInt8)) with
      | false => rfl
      | true => rw [h2''] at h1; simp at h1; rw [← h1] at hx; cases hx
    simp only [h2', Bool.false_eq_true, ite_false] at h1
    rw [← h1] at hx
    cases hx
    -- the seed or the native branch was taken
    split at hnat
    · rename_i hk
      subst hnat
      exact hseed (by simpa using hk)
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
    {basis : Array BasisElement} {monomial : Nat} {hint : Nat} {s s' : Workspace}
    {r : Except ComputeError (Option Nat)} {T : MonomialTable} {n : Nat}
    (hidx : Indexes index T n basis) (hn : context.variables = n)
    (hT : Coherent T n) (hT' : Coherent s.table n) (hext : Extends T s.table)
    (hL : Leads T basis) (hm : monomial < s.table.count)
    (h : (ReducerIndex.find context limits index basis monomial hint).run s = (r, s')) :
    Charges s s' ∧ s'.statistics.allocatedBytes = s.statistics.allocatedBytes ∧
      ∀ x, r = .ok x → Answer s.table n basis monomial x := by
  have hseed := seed_answer (context := context) (hint := hint) hidx hT' hext hL hm
  obtain ⟨pre, parent, hs, hv⟩ := hidx
  refine find_of hs hn hT hT' hext hL hm hseed (fun v hpv remaining h2 h3 => ?_) h
  obtain ⟨hsv, harity, hlead, hsort⟩ := hv v hpv
  exact lookupFrom_answer hsv hlead hsort harity hT hT' hext hL hm remaining 0 0 0
    (fun h => absurd rfl h)
    (by simpa [Native.Trie.lookupFrom] using h3) (by simpa [Native.Trie.lookupFrom] using h2)

/-- `choose` has the contract of `find`: an earlier choice is kept only while it
is a nonzero basis element whose leading monomial divides the query, and
otherwise `find` answers. -/
theorem choose_answer {context : Context} {limits : Limits} {index : ReducerIndex}
    {basis : Array BasisElement} {choices : Std.HashMap Nat Nat} {monomial : Nat} {hint : Nat}
    {s s' : Workspace} {r : Except ComputeError (Option Nat)} {T : MonomialTable} {n : Nat}
    (hidx : Indexes index T n basis) (hn : context.variables = n)
    (hT : Coherent T n) (hT' : Coherent s.table n) (hext : Extends T s.table)
    (hL : Leads T basis) (hm : monomial < s.table.count)
    (h : (ReducerIndex.choose context limits index basis choices monomial hint).run s = (r, s')) :
    Charges s s' ∧ s'.statistics.allocatedBytes = s.statistics.allocatedBytes ∧
      ∀ x, r = .ok x → Answer s.table n basis monomial x := by
  unfold ReducerIndex.choose at h
  split at h
  · rename_i b _
    rw [run_bind] at h
    cases h1 : (Computation.spend limits (context.variables + 1)).run s with
    | mk r1 s1 =>
    rw [h1] at h
    have c1 := spend_run h1
    have a1 : s1.statistics.allocatedBytes = s.statistics.allocatedBytes := by
      unfold Computation.spend at h1
      rw [run_bind, run_get] at h1
      simp only at h1
      split at h1 <;> cases h1 <;> rfl
    cases r1 with
    | error e => cases h; exact ⟨c1, a1, fun _ hx => by cases hx⟩
    | ok u =>
      simp only at h
      rw [run_bind, run_get] at h
      simp only at h
      split at h
      · rename_i hc
        cases h
        refine ⟨c1, a1, fun x hx => ?_⟩
        cases hx
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
        obtain ⟨⟨hlt, hnz⟩, hdiv⟩ := hc
        have hnz' : Nonzero basis b := ⟨hlt, hnz⟩
        refine ⟨hnz', ?_⟩
        rw [c1.table] at hdiv
        exact (divides_iff hT' (Nat.lt_of_lt_of_le (hL b hnz') hext.count) hm).mp hdiv
      · obtain ⟨c2, a2, h2⟩ := find_answer hidx hn hT (c1.table ▸ hT') (c1.table ▸ hext) hL
          (c1.table ▸ hm) h
        exact ⟨c1.trans c2, a2.trans a1, fun x hx => c1.table ▸ h2 x hx⟩
  · exact find_answer hidx hn hT hT' hext hL hm h

/-- info: 'HexGroebnerTheory.Refines.Index.choose_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms choose_answer

/-- info: 'HexGroebnerTheory.Refines.Index.find_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms find_answer

/-- info: 'HexGroebnerTheory.Refines.Index.build_indexes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms build_indexes

/-- info: 'HexGroebnerTheory.Refines.Index.build_charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms build_charges

end HexGroebnerTheory.Refines.Index