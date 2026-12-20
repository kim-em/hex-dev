/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Index.Trie
public import HexGroebnerTheory.Refines.Index.Bytes
public import HexGroebnerTheory.Refines.Index.Build
import all HexGroebner.Reducer
import all HexGroebner.Runtime
public import Std.Do
meta import Std.Tactic.Do

/-! Packed encoding of a reducer index.

`ReducerIndex.encode` writes six `u32` words per trie node (depth, edge start,
edge count, reducer plus one, priority, leading identifier) and concatenates
the nodes' edge buffers, each sorted by exponent. When it returns a view, that
view presents the same trie as the node array (`encode_view`): equal arity,
node count, depths and reducers, each node's edges sorted by exponent, with
each leaf's leading identifier in its sixth word.
Every outcome changes only the work and allocation counters
(`encode_charges`). Statements mention the private `encode`, so importers use
`import all`. -/

namespace HexGroebnerTheory.Refines.Index
open Hex.Groebner Std.Do

set_option linter.deprecated.syntax false

namespace Encode

/-- The edge order `encode` writes: by exponent. -/
abbrev byExponent : Nat × Nat → Nat × Nat → Bool := fun a b => decide (a.1 ≤ b.1)

theorem edgeList_fold (l : List (Nat × Nat)) (init : ByteArray) (hi : init.size % 8 = 0)
    (hl : ∀ e ∈ l, e.1 < 2 ^ 32 ∧ e.2 < 2 ^ 32) :
    edgeList (l.foldl (fun out e => Packed.push .u32 (Packed.push .u32 out e.1.toUInt64)
      e.2.toUInt64) init) = edgeList init ++ l ∧
    (l.foldl (fun out e => Packed.push .u32 (Packed.push .u32 out e.1.toUInt64)
      e.2.toUInt64) init).size = init.size + 8 * l.length := by
  induction l generalizing init with
  | nil => simp
  | cons e l ih =>
    have he := hl e List.mem_cons_self
    have h1 : e.1.toUInt64.toNat = e.1 :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le he.1 (by decide))
    have h2 : e.2.toUInt64.toNat = e.2 :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le he.2 (by decide))
    have hs : (Packed.push .u32 (Packed.push .u32 init e.1.toUInt64) e.2.toUInt64).size % 8 = 0 := by
      simp [Width.bytes]; omega
    obtain ⟨ih1, ih2⟩ := ih _ hs fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons]
    refine ⟨?_, ?_⟩
    · rw [ih1, edgeList_push _ _ _ hi (by omega) (by omega), h1, h2]
      simp
    · rw [ih2]; simp [Width.bytes]; omega

theorem edgeList_bound (e : ByteArray) : ∀ x ∈ edgeList e, x.1 < 2 ^ 32 ∧ x.2 < 2 ^ 32 := by
  intro x hx
  simp only [edgeList, List.mem_map] at hx
  obtain ⟨k, -, rfl⟩ := hx
  exact ⟨Bytes.toNat_read_lt _ _ _, Bytes.toNat_read_lt _ _ _⟩

/-- `sortEdges` lists the same edges sorted by exponent. -/
theorem edgeList_sortEdges (e : ByteArray) :
    edgeList (ReducerIndex.sortEdges e) = (edgeList e).mergeSort byExponent ∧
      (ReducerIndex.sortEdges e).size = 8 * (e.size / 8) := by
  have hb : ∀ x ∈ (edgeList e).mergeSort byExponent, x.1 < 2 ^ 32 ∧ x.2 < 2 ^ 32 :=
    fun x hx => edgeList_bound e x ((List.mergeSort_perm _ _).mem_iff.mp hx)
  have hz : (ByteArray.emptyWithCapacity e.size).size = 0 := rfl
  obtain ⟨h1, h2⟩ := edgeList_fold _ (ByteArray.emptyWithCapacity e.size) (by rw [hz]) hb
  have h0 : edgeList (ByteArray.emptyWithCapacity e.size) = [] := by
    simp [edgeList, hz]
  refine ⟨h1.trans (by rw [h0, List.nil_append]), h2.trans ?_⟩
  rw [List.length_mergeSort, hz]
  simp [edgeList]

theorem size_sortEdges (e : ByteArray) (he : e.size % 8 = 0) :
    (ReducerIndex.sortEdges e).size = e.size := by
  rw [(edgeList_sortEdges e).2]; omega

/-- Edge words preceding node `i` in the concatenated edge buffer. -/
def start (nodes : Array DivisorNode) (i : Nat) : Nat :=
  ((nodes.toList.take i).map fun node => node.edges.size / 8).sum

/-- Encoded reducer key: reducer plus one, or zero. -/
def keyOf (node : DivisorNode) : Nat :=
  match node.reducer with
  | some r => r + 1
  | none => 0

/-- The packed buffers after encoding the first `i` nodes. -/
structure Prefix (nodes : Array DivisorNode) (basis : Array BasisElement) (i : Nat)
    (data links : ByteArray) : Prop where
  size_data : data.size = 24 * i
  size_links : links.size = 8 * start nodes i
  bytes : ∀ b < i, ∀ j < nodes[b]!.edges.size,
    links[8 * start nodes b + j]! = (ReducerIndex.sortEdges nodes[b]!.edges)[j]!
  depths : ∀ b < i, Native.Trie.word data (6 * b) = nodes[b]!.depth
  first : ∀ b < i, Native.Trie.word data (6 * b + 1) = start nodes b
  count : ∀ b < i, Native.Trie.word data (6 * b + 2) = nodes[b]!.edges.size / 8
  keys : ∀ b < i, Native.Trie.word data (6 * b + 3) = keyOf nodes[b]!
  leading : ∀ b < i, ∀ r, nodes[b]!.reducer = some r →
    Native.Trie.word data (6 * b + 5) = lead basis r

theorem start_succ (nodes : Array DivisorNode) {i : Nat} (h : i < nodes.size) :
    start nodes (i + 1) = start nodes i + nodes[i]!.edges.size / 8 := by
  simp [start, List.take_add_one, getElem!_pos nodes i h, Array.getElem?_eq_getElem h]

theorem start_mono (nodes : Array DivisorNode) {i j : Nat} (h : i ≤ j) :
    start nodes i ≤ start nodes j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hi | hi
    · have : start nodes j ≤ start nodes (j + 1) := by
        simp only [start, List.take_add_one, List.map_append, List.sum_append]
        omega
      exact Nat.le_trans (ih (by omega)) this
    · rw [Nat.le_antisymm h hi]

theorem word_push_old (d : ByteArray) (v : UInt64) (k : Nat) (h : k * 4 + 4 ≤ d.size) :
    Native.Trie.word (Packed.push .u32 d v) k = Native.Trie.word d k :=
  Bytes.read_congr fun _ _ => Bytes.getElem!_push_lt _ _ _ (by omega)

theorem word_push_new (d : ByteArray) (v : UInt64) (k : Nat) (h : d.size = k * 4) :
    Native.Trie.word (Packed.push .u32 d v) k = v.toNat % 2 ^ 32 := by
  unfold Native.Trie.word
  rw [← h]
  exact Bytes.read_push d v

theorem toNat_word (x : Nat) (h : ¬x > 4294967295) : x.toUInt64.toNat % 2 ^ 32 = x := by
  simp only [Nat.toUInt64]
  rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.le_of_not_gt h) (by decide))]
  omega

theorem getElem!_append_left (a b : ByteArray) {j : Nat} (h : j < a.size) :
    (a ++ b)[j]! = a[j]! := by
  rw [getElem!_pos (a ++ b) j (by simp [ByteArray.size_append]; omega), getElem!_pos a j h,
    ByteArray.getElem_append_left h]

theorem getElem!_append_right (a b : ByteArray) {j : Nat} (h : j < b.size) :
    (a ++ b)[a.size + j]! = b[j]! := by
  rw [getElem!_pos (a ++ b) (a.size + j) (by simp [ByteArray.size_append]; omega),
    getElem!_pos b j h, ByteArray.getElem_append_right (by omega)]
  simp

/-- Encoding node `i` extends the prefix invariant. -/
theorem Prefix.step {nodes : Array DivisorNode} {basis : Array BasisElement} {i : Nat}
    {data links : ByteArray} (hedges : ∀ a < nodes.size, nodes[a]!.edges.size % 8 = 0)
    (hp : Prefix nodes basis i data links) (hi : i < nodes.size) (k p l : Nat)
    (hk : k = keyOf nodes[i]!) (hl : ∀ r, nodes[i]!.reducer = some r → l = lead basis r)
    (h0 : ¬nodes[i]!.depth > 4294967295) (h1 : ¬links.size / 8 > 4294967295)
    (h2 : ¬nodes[i]!.edges.size / 8 > 4294967295) (h3 : ¬k > 4294967295)
    (h5 : ¬l > 4294967295) :
    Prefix nodes basis (i + 1)
      (Packed.push .u32 (Packed.push .u32 (Packed.push .u32 (Packed.push .u32
        (Packed.push .u32 (Packed.push .u32 data nodes[i]!.depth.toUInt64)
          (links.size / 8).toUInt64) (nodes[i]!.edges.size / 8).toUInt64) k.toUInt64)
        p.toUInt64) l.toUInt64)
      (links ++ ReducerIndex.sortEdges nodes[i]!.edges) := by
  have hd := hp.size_data
  have hL := hp.size_links
  have hS := start_succ nodes hi
  have hE := hedges i hi
  have hZ := size_sortEdges _ hE
  have old : ∀ m, m * 4 + 4 ≤ data.size → Native.Trie.word
      (Packed.push .u32 (Packed.push .u32 (Packed.push .u32 (Packed.push .u32
        (Packed.push .u32 (Packed.push .u32 data nodes[i]!.depth.toUInt64)
          (links.size / 8).toUInt64) (nodes[i]!.edges.size / 8).toUInt64) k.toUInt64)
        p.toUInt64) l.toUInt64) m = Native.Trie.word data m := by
    intro m hm
    simp (disch := (first | omega | (simp only [Bytes.size_push, Width.bytes]; omega))) only [word_push_old]
  have startb : ∀ b < i, start nodes b + nodes[b]!.edges.size / 8 ≤ start nodes i := by
    intro b hb
    rw [← start_succ nodes (by omega)]
    exact start_mono nodes hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Bytes.size_push, Width.bytes]; omega
  · rw [ByteArray.size_append, hS]; omega
  · intro b hb j hj
    rcases Nat.lt_or_ge b i with hb' | hb'
    · have := startb b hb'
      have := hedges b (by omega)
      rw [getElem!_append_left _ _ (by omega)]
      exact hp.bytes b hb' j hj
    · have hb : b = i := by omega
      subst hb
      rw [show 8 * start nodes b + j = links.size + j by omega]
      exact getElem!_append_right _ _ (by omega)
  · intro b hb
    rcases Nat.lt_or_ge b i with hb' | hb'
    · rw [old _ (by omega)]; exact hp.depths b hb'
    · obtain rfl : b = i := by omega
      simp (disch := (first | omega | (simp only [Bytes.size_push, Width.bytes]; omega))) only [word_push_old, word_push_new]
      exact toNat_word _ h0
  · intro b hb
    rcases Nat.lt_or_ge b i with hb' | hb'
    · rw [old _ (by omega)]; exact hp.first b hb'
    · obtain rfl : b = i := by omega
      simp (disch := (first | omega | (simp only [Bytes.size_push, Width.bytes]; omega))) only [word_push_old, word_push_new]
      rw [toNat_word _ h1]; omega
  · intro b hb
    rcases Nat.lt_or_ge b i with hb' | hb'
    · rw [old _ (by omega)]; exact hp.count b hb'
    · obtain rfl : b = i := by omega
      simp (disch := (first | omega | (simp only [Bytes.size_push, Width.bytes]; omega))) only [word_push_old, word_push_new]
      exact toNat_word _ h2
  · intro b hb
    rcases Nat.lt_or_ge b i with hb' | hb'
    · rw [old _ (by omega)]; exact hp.keys b hb'
    · obtain rfl : b = i := by omega
      simp (disch := (first | omega | (simp only [Bytes.size_push, Width.bytes]; omega))) only [word_push_old, word_push_new]
      rw [toNat_word _ h3, hk]
  · intro b hb r hr
    rcases Nat.lt_or_ge b i with hb' | hb'
    · rw [old _ (by omega)]; exact hp.leading b hb' r hr
    · obtain rfl : b = i := by omega
      simp (disch := (first | omega | (simp only [Bytes.size_push, Width.bytes]; omega))) only [word_push_new]
      rw [toNat_word _ h5, hl r hr]

/-- The packed view encodes `nodes`: same arity and node count, and every node
has the same depth and reducer and its edges sorted by exponent, with the reducer's leading identifier
stored in its sixth word. -/
def Encoded (context : Context) (nodes : Array DivisorNode) (basis : Array BasisElement)
    (v : Native.Trie.View) : Prop :=
  v.arity = context.variables ∧ (Graph.ofView v).size = nodes.size ∧
    ∀ a < nodes.size, (Graph.ofView v).depth a = (Graph.ofNodes nodes).depth a ∧
      (Graph.ofView v).edges a = ((Graph.ofNodes nodes).edges a).mergeSort Encode.byExponent ∧
      (Graph.ofView v).reducer a = (Graph.ofNodes nodes).reducer a ∧
      ∀ r, nodes[a]!.reducer = some r → Native.Trie.word v.nodes (6 * a + 5) = lead basis r

/-- A complete prefix yields an encoded view. -/
theorem Prefix.view {context : Context} {nodes : Array DivisorNode} {basis : Array BasisElement}
    {data links : ByteArray} {maximum : UInt64}
    (hedges : ∀ a < nodes.size, nodes[a]!.edges.size % 8 = 0)
    (hp : Prefix nodes basis nodes.size data links) (v : Native.Trie.View)
    (hv : Native.Trie.View.check context.variables data links maximum = some v) :
    Encoded context nodes basis v := by
  simp only [Native.Trie.View.check] at hv
  split at hv
  · cases hv
    refine ⟨rfl, ?_, ?_⟩
    · simp only [Graph.ofView, hp.size_data]; omega
    · intro a ha
      refine ⟨hp.depths a ha, ?_, ?_, hp.leading a ha⟩
      · rw [show (Graph.ofNodes nodes).edges a = edgeList nodes[a]!.edges from rfl,
          ← (edgeList_sortEdges _).1]
        simp only [Graph.ofView, edgeList]
        rw [hp.count a ha, hp.first a ha, size_sortEdges _ (hedges a ha)]
        apply List.map_congr_left
        intro k hk
        simp only [List.mem_range] at hk
        have he := hedges a ha
        have hb := hp.bytes a ha
        refine Prod.ext ?_ ?_ <;> simp only <;> rw [Bytes.toNat_read] <;>
          unfold Native.Trie.word <;> apply Bytes.read_congr <;> intro j hj <;>
          simp only [Width.bytes] at hj ⊢
        · rw [show 2 * (start nodes a + k) * 4 + j = 8 * start nodes a + (2 * k * 4 + j) by ring]
          exact hb _ (by omega)
        · rw [show (2 * (start nodes a + k) + 1) * 4 + j =
            8 * start nodes a + ((2 * k + 1) * 4 + j) by ring]
          exact hb _ (by omega)
      · simp only [Graph.ofView, Graph.ofNodes]
        rw [hp.keys a ha]
        unfold keyOf
        split <;> simp_all
  · cases hv

theorem Prefix.init (nodes : Array DivisorNode) (basis : Array BasisElement) (c c' : Nat) :
    Prefix nodes basis 0 (ByteArray.emptyWithCapacity c) (ByteArray.emptyWithCapacity c') where
  size_data := rfl
  size_links := by simp [start]; rfl
  bytes := by simp
  depths := by simp
  first := by simp
  count := by simp
  keys := by simp
  leading := by simp

theorem range_cursor {count : Nat} {pref suff : List Nat} {cur : Nat}
    (h : [:count].toList = pref ++ cur :: suff) : cur = pref.length ∧ pref.length < count := by
  have length := congrArg List.length h
  simp [Std.Legacy.Range.toList] at length
  have bound : pref.length < count := by omega
  have value := congrArg (fun xs => xs[pref.length]?) h
  simp only [Std.Legacy.Range.toList] at value
  simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at value
  rw [List.getElem?_range' bound, List.getElem?_append_right (Nat.le_refl _)] at value
  simp only [Nat.sub_self, List.getElem?_cons_zero, Nat.one_mul, Nat.zero_add,
    Option.some.injEq] at value
  exact ⟨value.symm, bound⟩

end Encode

/-- Raising the work and allocation counters is a charge. -/
theorem Charges.update (s : Workspace) (w a : Nat) (hw : s.statistics.work ≤ w)
    (ha : s.statistics.allocatedBytes ≤ a) :
    Charges s ⟨s.table, { s.statistics with work := w, allocatedBytes := a }, s.support⟩ :=
  ⟨rfl, rfl, hw, ha, rfl⟩


/-- Hoare triple for `encode`: only counters change, and with word-aligned
edge buffers every returned view encodes the nodes. -/
theorem encode_triple (context : Context) (limits : Limits) (nodes : Array DivisorNode)
    (basis : Array BasisElement) (s : Workspace) :
    Triple (m := Computation) (ps := .except ComputeError (.arg Workspace .pure))
      (ReducerIndex.encode context limits nodes basis)
      (fun st => ⌜st = s⌝)
      (fun r st => ⌜Charges s st ∧ ((∀ a < nodes.size, nodes[a]!.edges.size % 8 = 0) →
        ∀ v, r = some v → Encode.Encoded context nodes basis v)⌝,
        fun _ st => ⌜Charges s st⌝, PUnit.unit) := by
  unfold ReducerIndex.encode
  simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil]
  mvcgen [Computation.spend, Computation.allocate] invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ st => ⌜Charges s st ∧ r = none⌝)
      (onContinue := fun cursor _ st => ⌜Charges s st⌝)
      (onExcept := (fun _ st => ⌜Charges s st⌝, PUnit.unit))
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ st => ⌜Charges s st ∧ r = none⌝)
      (onContinue := fun cursor _ st => ⌜Charges s st⌝)
      (onExcept := (fun _ st => ⌜Charges s st⌝, PUnit.unit))
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ st => ⌜Charges s st ∧ r = none⌝)
      (onContinue := fun cursor b st => ⌜Charges s st ∧ ((∀ a < nodes.size, nodes[a]!.edges.size % 8 = 0) →
        Encode.Prefix nodes basis cursor.prefix.length b.1 b.2.1)⌝)
      (onExcept := (fun _ st => ⌜Charges s st⌝, PUnit.unit))
  all_goals try (simp_all [Charges.refl]; done)
  case vc5 =>
    subst_vars; exact Charges.update _ _ _ (Nat.le_add_right _ _) (Nat.le_refl _)
  case vc6 =>
    subst_vars; exact Charges.update _ _ _ (Nat.le_add_right _ _) (Nat.le_refl _)
  case vc15 =>
    subst_vars
    exact Or.inl ⟨trivial, Charges.update _ _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩
  case vc33 =>
    rename_i hr
    obtain ⟨-, hc⟩ | ⟨_, h, -⟩ := hr
    · exact Or.inl ⟨trivial, hc, fun _ => Encode.Prefix.init _ _ _ _⟩
    · simp_all
  case vc25 =>
    rename_i pref cur suff hcur b reducer hred h9 _ _ hinv h0 h1 h2 h3 _ h5 _
    obtain ⟨hcur, hlt⟩ := Encode.range_cursor hcur
    subst hcur
    obtain ⟨-, hc, hp⟩ | ⟨_, -, h, -⟩ := hinv
    · refine Or.inl ⟨trivial, hc, fun hedges => ?_⟩
      simp only [List.length_append, List.length_singleton]
      exact Encode.Prefix.step hedges (hp hedges) hlt _ _ _ (by simp [Encode.keyOf, hred])
        (fun r hr => by rw [hred] at hr; cases hr; rfl) h0 h1 h2 h3 h5
    · cases h
  case vc32 =>
    rename_i pref cur suff hcur b x hx hxeq _ hinv h0 h1 h2 h3 _ h5 _
    obtain ⟨hcur, hlt⟩ := Encode.range_cursor hcur
    subst hcur
    have hnone : nodes[pref.length]!.reducer = none := by
      cases h : x
      · exact hxeq.trans h
      · exact (hx _ h).elim
    obtain ⟨-, hc, hp⟩ | ⟨_, -, h, -⟩ := hinv
    · refine Or.inl ⟨trivial, hc, fun hedges => ?_⟩
      simp only [List.length_append, List.length_singleton]
      exact Encode.Prefix.step hedges (hp hedges) hlt _ _ _ (by simp [Encode.keyOf, hnone])
        (fun r hr => by rw [hnone] at hr; cases hr) h0 h1 h2 h3 h5
    · cases h
  case vc35 =>
    rename_i hrx _ hmain
    obtain ⟨-, hc, hp⟩ | ⟨_, h, -⟩ := hmain
    · refine ⟨hc, fun hedges v hv => Encode.Prefix.view hedges ?_ v hv⟩
      simpa [Std.Legacy.Range.toList] using hp hedges
    · simp_all
/-- Read a `Computation` triple with an exact initial state off its run. -/
theorem run_of_triple {α : Type} {x : Computation α} {s : Workspace}
    {P : α → Workspace → Prop} {E : ComputeError → Workspace → Prop}
    (h : Triple (m := Computation) (ps := .except ComputeError (.arg Workspace .pure)) x
      (fun st => ⌜st = s⌝) (fun r st => ⌜P r st⌝, fun e st => ⌜E e st⌝, PUnit.unit)) :
    match x.run s with
    | (.ok r, st) => P r st
    | (.error e, st) => E e st := by
  rw [Triple.iff] at h
  have result := h s rfl
  cases hr : x.run s with
  | mk value st =>
    change x s = (value, st) at hr
    cases value <;> simpa [Std.Do.WP.wp, ExceptT.run, StateT.run, Id.run, Pure.pure, hr] using result

/-- A packed view produced by `encode` presents the same trie as the node array:
same arity, node count, depths and reducers, each node's edges sorted by
exponent, and each leaf's sixth
word is its reducer's leading identifier. -/
theorem encode_view {context : Context} {limits : Limits} {nodes : Array DivisorNode}
    {basis : Array BasisElement} {s s' : Workspace} {v : Native.Trie.View}
    (hedges : ∀ a < nodes.size, nodes[a]!.edges.size % 8 = 0)
    (h : (ReducerIndex.encode context limits nodes basis).run s = (.ok (some v), s')) :
    v.arity = context.variables ∧ (Graph.ofView v).size = nodes.size ∧
    ∀ a < nodes.size, (Graph.ofView v).depth a = (Graph.ofNodes nodes).depth a ∧
      (Graph.ofView v).edges a = ((Graph.ofNodes nodes).edges a).mergeSort Encode.byExponent ∧
      (Graph.ofView v).reducer a = (Graph.ofNodes nodes).reducer a ∧
      ∀ r, nodes[a]!.reducer = some r → Native.Trie.word v.nodes (6 * a + 5) = lead basis r := by
  have := run_of_triple (encode_triple context limits nodes basis s)
  rw [h] at this
  exact this.2 hedges v rfl

/-- `encode` changes only the work and allocation counters, on every outcome. -/
theorem encode_charges {context : Context} {limits : Limits} {nodes : Array DivisorNode}
    {basis : Array BasisElement} {s s' : Workspace} {r : Except ComputeError (Option Native.Trie.View)}
    (h : (ReducerIndex.encode context limits nodes basis).run s = (r, s')) : Charges s s' := by
  have := run_of_triple (encode_triple context limits nodes basis s)
  rw [h] at this
  cases r with
  | ok r => exact this.1
  | error e => exact this

/--
info: '_private.HexGroebnerTheory.Refines.Index.Encode.0.HexGroebnerTheory.Refines.Index.encode_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms encode_view

/--
info: '_private.HexGroebnerTheory.Refines.Index.Encode.0.HexGroebnerTheory.Refines.Index.encode_charges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms encode_charges

end HexGroebnerTheory.Refines.Index
