/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Index.Basic

@[expose] public section

/-! Divisibility tries and their depth-first traversal.

A `Graph` presents a trie through accessors, so the `DivisorNode` array built
by `ReducerIndex.build` (`Graph.ofNodes`) and its packed encoding
(`Graph.ofView`) share one specification. `Graph.Spec` states that the trie
is a rooted tree whose node at depth `d` stores a prefix `pre a` of `d`
exponents, whose leaves at depth `n` hold nonzero basis elements with exactly
that exponent vector, and in which every nonzero basis element has a leaf.

A traversal that pops nodes from a stack and pushes the children whose edge
exponent is at most the query's keeps `Frontier`, `Below` and, when it expands
every visited inner node, `Closed`. Once the stack is empty, `Spec.visited`
says that every node whose prefix is bounded by the query was visited. -/

namespace HexGroebnerTheory.Refines.Index
open Hex.Groebner

/-- A trie read through accessors: node count, depth, `(exponent, child)`
edges in order, and the optional basis element stored at a node. -/
structure Graph where
  size : Nat
  depth : Nat → Nat
  edges : Nat → List (Nat × Nat)
  reducer : Nat → Option Nat

/-- The `(exponent, child)` pairs of a packed edge buffer. -/
def edgeList (e : ByteArray) : List (Nat × Nat) :=
  (List.range (e.size / 8)).map fun k =>
    ((Packed.read .u32 e (2 * k)).toNat, (Packed.read .u32 e (2 * k + 1)).toNat)

namespace Graph

/-- The trie of a `DivisorNode` array. -/
def ofNodes (nodes : Array DivisorNode) : Graph where
  size := nodes.size
  depth a := nodes[a]!.depth
  edges a := edgeList nodes[a]!.edges
  reducer a := nodes[a]!.reducer

/-- The trie of a packed encoding: six words per node (depth, edge start,
edge count, reducer plus one, priority, leading identifier) and two words per
edge (exponent, child). -/
def ofView (v : Native.Trie.View) : Graph where
  size := v.nodes.size / 24
  depth a := Native.Trie.word v.nodes (6 * a)
  edges a := (List.range (Native.Trie.word v.nodes (6 * a + 2))).map fun k =>
    (Native.Trie.word v.edges (2 * (Native.Trie.word v.nodes (6 * a + 1) + k)),
      Native.Trie.word v.edges (2 * (Native.Trie.word v.nodes (6 * a + 1) + k) + 1))
  reducer a := if Native.Trie.word v.nodes (6 * a + 3) = 0 then none
    else some (Native.Trie.word v.nodes (6 * a + 3) - 1)

/-- `G` is a divisibility trie over `T` at arity `n`, with prefixes `pre` and
parent map `parent`, whose leaves hold nonzero elements of `basis` and which
covers `basis`: the leading monomial of every nonzero element is a multiple of
a leaf's. The trie of `ReducerIndex.build` has a leaf for every nonzero
element; F4 rounds index only the elements still eligible for new pairs,
which cover the retired ones. -/
structure Spec (G : Graph) (T : MonomialTable) (n : Nat) (basis : Array BasisElement)
    (pre : Nat → Nat → Nat) (parent : Nat → Nat) : Prop where
  pos : 0 < G.size
  root : G.depth 0 = 0
  depth : ∀ a < G.size, G.depth a ≤ n
  child : ∀ a < G.size, ∀ e ∈ G.edges a, 0 < e.2 ∧ e.2 < G.size ∧ parent e.2 = a ∧
    G.depth e.2 = G.depth a + 1 ∧ (∀ i < G.depth a, pre e.2 i = pre a i) ∧
    pre e.2 (G.depth a) = e.1
  nodup : ∀ a < G.size, ((G.edges a).map (·.2)).Nodup
  parent : ∀ c, 0 < c → c < G.size → parent c < G.size ∧ ∃ l, (l, c) ∈ G.edges (parent c)
  reducer : ∀ a < G.size, ∀ r, G.reducer a = some r → G.depth a = n ∧ Nonzero basis r ∧
    ∀ i < n, pre a i = (T.exponent (lead basis r) i).toNat
  complete : ∀ r, Nonzero basis r → ∃ a < G.size, G.depth a = n ∧ (G.reducer a).isSome ∧
    ∀ i < n, pre a i ≤ (T.exponent (lead basis r) i).toNat

/-- `G` is a divisibility trie of the nonzero elements of `basis`. -/
def Valid (G : Graph) (T : MonomialTable) (n : Nat) (basis : Array BasisElement) : Prop :=
  ∃ pre parent, G.Spec T n basis pre parent

/-- Graphs agreeing on every node have the same specification. -/
theorem Spec.congr {G G' : Graph} {T n basis pre parent} (h : G.Spec T n basis pre parent)
    (size : G'.size = G.size) (depth : ∀ a < G.size, G'.depth a = G.depth a)
    (edges : ∀ a < G.size, (G'.edges a).Perm (G.edges a))
    (reducer : ∀ a < G.size, G'.reducer a = G.reducer a) : G'.Spec T n basis pre parent where
  pos := size ▸ h.pos
  root := (depth 0 h.pos).trans h.root
  depth a ha := (depth a (size ▸ ha)) ▸ h.depth a (size ▸ ha)
  child a ha e he := by
    have ha' : a < G.size := size ▸ ha
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h.child a ha' e ((edges a ha').mem_iff.mp he)
    refine ⟨h0, size ▸ h1, h2, ?_, ?_, ?_⟩
    · rw [depth _ h1, depth a ha', h3]
    · rw [depth a ha']; exact h4
    · rw [depth a ha']; exact h5
  nodup a ha := ((edges a (size ▸ ha)).map _).nodup_iff.mpr (h.nodup a (size ▸ ha))
  parent c hc hc' := by
    obtain ⟨h1, l, hl⟩ := h.parent c hc (size ▸ hc')
    exact ⟨size ▸ h1, l, (edges _ h1).mem_iff.mpr hl⟩
  reducer a ha r hr := by
    rw [reducer a (size ▸ ha)] at hr
    rw [depth a (size ▸ ha)]
    exact h.reducer a (size ▸ ha) r hr
  complete r hr := by
    obtain ⟨a, ha, h1, h2, h3⟩ := h.complete r hr
    exact ⟨a, size ▸ ha, (depth a ha).trans h1, (reducer a ha) ▸ h2, h3⟩

/-! # Depth-first traversal -/

/-- Stack `pending` and visited list `S` of a traversal from the root: no node
occurs twice, and the parent of every reached nonroot node has been visited. -/
structure Frontier (G : Graph) (parent : Nat → Nat) (pending S : List Nat) : Prop where
  nodup : (pending ++ S).Nodup
  lt : ∀ a ∈ pending ++ S, a < G.size
  root : 0 ∈ pending ++ S
  parent : ∀ a ∈ pending ++ S, a ≠ 0 → parent a ∈ S

/-- Every listed node has its prefix bounded by the query exponents `q`. -/
def Below (G : Graph) (pre : Nat → Nat → Nat) (q : Nat → Nat) (L : List Nat) : Prop :=
  ∀ a ∈ L, ∀ i < G.depth a, pre a i ≤ q i

/-- Every visited inner node has pushed every child bounded by the query. -/
def Closed (G : Graph) (n : Nat) (q : Nat → Nat) (pending S : List Nat) : Prop :=
  ∀ a ∈ S, G.depth a < n → ∀ e ∈ G.edges a, e.1 ≤ q (G.depth a) → e.2 ∈ pending ++ S

/-- Children of `a` whose edge exponent is at most the query's. -/
def kids (G : Graph) (q : Nat → Nat) (a : Nat) : List Nat :=
  ((G.edges a).filter fun e => decide (e.1 ≤ q (G.depth a))).map (·.2)

variable {G : Graph} {T : MonomialTable} {n : Nat} {basis : Array BasisElement}
  {pre : Nat → Nat → Nat} {parent : Nat → Nat} {q : Nat → Nat}

theorem Frontier.init (hs : G.Spec T n basis pre parent) : Frontier G parent [0] [] where
  nodup := by simp
  lt a ha := by simp at ha; exact ha ▸ hs.pos
  root := by simp
  parent a ha h := by simp at ha; exact absurd ha h

theorem Frontier.length_le (hf : Frontier G parent P S) : (P ++ S).length ≤ G.size := by
  have h := List.toFinset_card_of_nodup hf.nodup
  rw [← h, ← Finset.card_range G.size]
  apply Finset.card_le_card
  intro a ha
  simpa using hf.lt a (by simpa using ha)

theorem Frontier.empty (hf : Frontier G parent P S) (hS : S.length = G.size) : P = [] := by
  have := hf.length_le
  simp only [List.length_append] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- Popping `x` and pushing some of its children preserves the frontier. -/
theorem Frontier.step (hs : G.Spec T n basis pre parent) (hf : Frontier G parent (P ++ [x]) S)
    {K : List Nat} (hK : K.Sublist ((G.edges x).map (·.2))) :
    Frontier G parent (P ++ K) (x :: S) := by
  have hx : x < G.size := hf.lt x (by simp)
  have kid : ∀ c ∈ K, 0 < c ∧ c < G.size ∧ parent c = x := by
    intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hK.subset hc)
    obtain ⟨h0, h1, h2, -⟩ := hs.child x hx e he
    exact ⟨h0, h1, h2⟩
  have fresh : ∀ c ∈ K, c ∉ P ++ [x] ++ S := by
    intro c hc hmem
    obtain ⟨h0, -, h2⟩ := kid c hc
    have hp := hf.parent c hmem (by omega)
    rw [h2] at hp
    have := hf.nodup
    simp only [List.append_assoc, List.singleton_append] at this
    rw [List.nodup_append] at this
    exact (List.nodup_cons.mp this.2.1).1 hp
  have hKnd : K.Nodup := hK.nodup (hs.nodup x hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hold := hf.nodup
    simp only [List.append_assoc, List.singleton_append] at hold ⊢
    rw [List.nodup_append] at hold ⊢
    refine ⟨hold.1, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hKnd, hold.2.1, ?_⟩
      intro a ha b hb hab
      subst hab
      exact fresh a ha (by simp [hb])
    · intro a ha b hb hab
      subst hab
      simp only [List.mem_append] at hb
      rcases hb with hb | hb
      · exact fresh a hb (by simp [ha])
      · exact hold.2.2 a ha a hb rfl
  · intro a ha
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with (ha | ha) | ha | ha
    · exact hf.lt a (by simp [ha])
    · exact (kid a ha).2.1
    · exact ha ▸ hx
    · exact hf.lt a (by simp [ha])
  · have := hf.root
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · intro a ha h0
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with (ha | ha) | ha | ha
    · exact List.mem_cons_of_mem _ (hf.parent a (by simp [ha]) h0)
    · rw [(kid a ha).2.2]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hf.parent a (by simp [ha]) h0)
    · exact List.mem_cons_of_mem _ (hf.parent a (by simp [ha]) h0)

theorem kids_sublist (G : Graph) (q : Nat → Nat) (a : Nat) :
    (kids G q a).Sublist ((G.edges a).map (·.2)) :=
  (List.filter_sublist).map _

theorem Below.init (hs : G.Spec T n basis pre parent) : Below G pre q [0] := by
  intro a ha i hi
  simp at ha
  subst ha
  rw [hs.root] at hi
  omega

/-- Popping `x` and pushing children bounded by the query preserves `Below`. -/
theorem Below.step (hs : G.Spec T n basis pre parent) (hx : x < G.size)
    (hb : Below G pre q (P ++ [x] ++ S)) {K : List Nat} (hK : K.Sublist (kids G q x)) :
    Below G pre q (P ++ K ++ x :: S) := by
  intro a ha i hi
  simp only [List.mem_append, List.mem_cons] at ha
  rcases ha with (ha | ha) | ha | ha
  · exact hb a (by simp [ha]) i hi
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hK.subset ha)
    obtain ⟨he, hle⟩ := List.mem_filter.mp he
    obtain ⟨-, -, -, h3, h4, h5⟩ := hs.child x hx e he
    rw [h3] at hi
    by_cases hix : i < G.depth x
    · rw [h4 i hix]; exact hb x (by simp) i hix
    · have : i = G.depth x := by omega
      subst this
      rw [h5]
      simpa using hle
  · exact ha ▸ hb x (by simp) i (ha ▸ hi)
  · exact hb a (by simp [ha]) i hi

theorem Closed.init : Closed G n q [0] [] := by
  intro a ha
  simp at ha

/-- Visiting a node at depth at least `n` without pushing preserves `Closed`. -/
theorem Closed.leaf (hc : Closed G n q (P ++ [x]) S) (hx : n ≤ G.depth x) :
    Closed G n q P (x :: S) := by
  intro a ha hd e he hle
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  · omega
  · have := hc a ha hd e he hle
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto

/-- Visiting a node and pushing all its bounded children preserves `Closed`. -/
theorem Closed.expand (hc : Closed G n q (P ++ [x]) S) :
    Closed G n q (P ++ kids G q x) (x :: S) := by
  intro a ha hd e he hle
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  · simp only [List.mem_append]
    left; right
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simpa using hle⟩, rfl⟩
  · have := hc a ha hd e he hle
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto

/-- A completed traversal has visited every node bounded by the query. -/
theorem Spec.visited (hs : G.Spec T n basis pre parent) (hf : Frontier G parent [] S)
    (hc : Closed G n q [] S) :
    ∀ a < G.size, (∀ i < G.depth a, pre a i ≤ q i) → a ∈ S := by
  intro a
  induction h : G.depth a generalizing a with
  | zero =>
    intro ha _
    by_cases h0 : a = 0
    · subst h0; simpa using hf.root
    · obtain ⟨hp, l, hl⟩ := hs.parent a (by omega) ha
      have := (hs.child _ hp _ hl).2.2.2.1
      simp at this; omega
  | succ d ih =>
    intro ha hq
    by_cases h0 : a = 0
    · rw [h0, hs.root] at h; omega
    obtain ⟨hp, l, hl⟩ := hs.parent a (by omega) ha
    obtain ⟨-, -, -, h3, h4, h5⟩ := hs.child _ hp _ hl
    simp only at h3 h4 h5
    have hd : G.depth (parent a) = d := by omega
    have hpS : parent a ∈ S := ih (parent a) hd hp (fun i hi => by
      rw [← h4 i (hd ▸ hi)]; exact hq i (by omega))
    have hn : G.depth (parent a) < n := by
      have := hs.depth a ha; omega
    have := hc (parent a) hpS hn (l, a) hl (by
      simp only; rw [← h5]; exact hq _ (by omega))
    simpa using this

end Graph
end HexGroebnerTheory.Refines.Index
