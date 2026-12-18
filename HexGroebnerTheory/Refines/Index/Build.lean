/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Index.Trie
public import HexGroebnerTheory.Refines.Index.Bytes
import all HexGroebner.Reducer
import all HexGroebner.Runtime
import all HexGroebner.Monomial
public import Std.Do
meta import Std.Tactic.Do

public section

/-! `ReducerIndex.build` constructs a divisibility trie.

The insertion loop of `build` is restated as `descend` (one coordinate) and
`insert` (one basis element). Each nonzero element follows or creates the
edges labelled by its leading exponents and is stored at the leaf of depth
`n` unless that leaf already holds a sparser element. The loop maintains
`Shape` (the fields of `Graph.Spec` other than completeness, plus whole edge
records) and `Covers` (every processed nonzero element has a leaf with its
exponents). `build_spec` concludes `Graph.Valid` for the built nodes and
exhibits the state from which the final `encode` call runs; `build_pack`
says every outcome charges only work and allocation before that call. -/

open Hex.Groebner

namespace HexGroebnerTheory.Refines.Index

/-- One coordinate step of inserting `leading`: follow or create an edge. -/
def descend (limits : Limits) (table : MonomialTable) (leading coordinate : Nat)
    (nodes : Array DivisorNode) (node : Nat) : Computation (ForInStep (Array DivisorNode × Nat)) :=
  have exponent := table.exponent leading coordinate
  have count := nodes[node]!.edges.size / 8
  do
  Computation.spend limits (count + 1)
  have child : ℕ := ReducerIndex.edge nodes[node]!.edges exponent count 0
  if child < count then
      have node := (Packed.read Width.u32 nodes[node]!.edges (2 * child + 1)).toNat
      pure (ForInStep.yield (nodes, node))
    else do
      Computation.allocate limits 8
      have id : ℕ := nodes.size
      have __do_jp : Unit → Computation (ForInStep (Array DivisorNode × ℕ)) := fun __r =>
        have nodes :=
          nodes.modify node fun n =>
            { edges := Packed.push Width.u32 (Packed.push Width.u32 n.edges exponent) id.toUInt64,
              reducer := n.reducer, depth := n.depth }
        have nodes := nodes.push { depth := coordinate + 1 }
        have node := id
        pure (ForInStep.yield (nodes, node))
      if id > 4294967295 then do
          let __r ← throw (ComputeError.representation MonomialError.index)
          __do_jp __r
        else __do_jp ()

/-- The packed encoding `build` attaches to its nodes (`ReducerIndex.encode`). -/
def pack (context : Context) (limits : Limits) (nodes : Array DivisorNode)
    (basis : Array BasisElement) : Computation (Option Native.Trie.View) :=
  ReducerIndex.encode context limits nodes basis

private theorem pack_eq : pack = ReducerIndex.encode := rfl

/-- One basis element of `ReducerIndex.build`. -/
def insert (context : Context) (limits : Limits) (basis : Array BasisElement)
    (table : MonomialTable) (reducer : Nat) (nodes : Array DivisorNode) :
    Computation (ForInStep (Array DivisorNode)) :=
  have p := basis[reducer]!.polynomial
  if (p.size == 0) = true then pure (ForInStep.yield nodes)
  else
    have leading := p.monomial 0
    have node := 0
    do
    let __s ← forIn [:context.variables] (nodes, node) fun coordinate __s =>
      descend limits table leading coordinate __s.1 __s.2
    have nodes : Array DivisorNode := __s.1
    have node : ℕ := __s.2
    Computation.spend limits 1
    have old : Option ℕ := nodes[node]!.reducer
    if (old.isNone || decide (p.size < basis[old.getD reducer]!.polynomial.size)) = true then
        have nodes := nodes.modify node fun n => { edges := n.edges, reducer := some reducer, depth := n.depth }
        pure (ForInStep.yield nodes)
      else pure (ForInStep.yield nodes)

private theorem build_eq (context : Context) (limits : Limits) (basis : Array BasisElement) :
    ReducerIndex.build context limits basis = (do
      let st ← get
      let nodes ← forIn [:basis.size] (#[{}] : Array DivisorNode) (insert context limits basis st.table)
      let packed ← pack context limits nodes basis
      pure { nodes, packed, leaves := ReducerIndex.leafMap nodes }) := rfl


theorem run_bind {α β : Type} (x : Computation α) (f : α → Computation β) (s : Workspace) :
    (x >>= f).run s = match x.run s with
      | (.ok a, s₁) => (f a).run s₁
      | (.error e, s₁) => (.error e, s₁) := by
  show (ExceptT.bind x f).run s = _
  simp only [ExceptT.bind, ExceptT.run, ExceptT.mk]
  show (StateT.bind x _ s) = _
  simp only [StateT.bind]
  cases x s with
  | mk r s₁ => cases r <;> rfl

theorem run_pure {α : Type} (a : α) (s : Workspace) :
    (pure a : Computation α).run s = (.ok a, s) := rfl

/-- Invariant reasoning for a `for` loop over `List.range'` whose body always yields. -/
theorem loop {β : Type} (f : Nat → β → Computation (ForInStep β))
    (Q : Nat → β → Workspace → Prop) (E : Workspace → Prop) :
    ∀ (m start : Nat),
    (∀ k b s r s', start ≤ k → k < start + m → Q k b s → (f k b).run s = (r, s') →
      match r with
      | .ok (.yield b') => Q (k + 1) b' s'
      | .ok (.done _) => False
      | .error _ => E s') →
    ∀ b s r s', Q start b s → (forIn (List.range' start m) b f).run s = (r, s') →
      match r with
      | .ok b' => Q (start + m) b' s'
      | .error _ => E s' := by
  intro m
  induction m with
  | zero =>
    intro start _ b s r s' hq h
    simp only [List.range'_zero, List.forIn_nil, run_pure] at h
    cases h
    simpa using hq
  | succ m ih =>
    intro start hf b s r s' hq h
    simp only [List.range'_succ, List.forIn_cons] at h
    rw [run_bind] at h
    have step := hf start b s
    revert h step
    cases (f start b).run s with
    | mk r₁ s₁ =>
      intro h step
      have step := step r₁ s₁ (Nat.le_refl _) (by omega) hq rfl
      cases r₁ with
      | error e => cases h; exact step
      | ok st =>
        cases st with
        | done _ => exact step.elim
        | yield b' =>
          simp only at h
          have := ih (start + 1) (fun k b s r s' h1 h2 => hf k b s r s' (by omega) (by omega)) b' s₁ r s' step h
          rw [show start + 1 + m = start + (m + 1) by omega] at this
          exact this


/-! Array, edge-buffer and charge helpers. -/

theorem getElem!_modify {xs : Array DivisorNode} {j i : Nat} (f : DivisorNode → DivisorNode)
    (h : i < xs.size) : (xs.modify j f)[i]! = if j = i then f xs[i]! else xs[i]! := by
  rw [getElem!_pos (xs.modify j f) i (by simpa using h), Array.getElem_modify,
    getElem!_pos xs i h]

theorem getElem!_push_lt {xs : Array DivisorNode} {x : DivisorNode} {i : Nat} (h : i < xs.size) :
    (xs.push x)[i]! = xs[i]! := by
  rw [getElem!_pos (xs.push x) i (by simp; omega), Array.getElem_push_lt h, getElem!_pos xs i h]

theorem getElem!_push_eq {xs : Array DivisorNode} {x : DivisorNode} :
    (xs.push x)[xs.size]! = x := by
  rw [getElem!_pos (xs.push x) xs.size (by simp), Array.getElem_push_eq]

theorem read_push_lt (d : ByteArray) (v : UInt64) {i : Nat} (h : i * 4 + 4 ≤ d.size) :
    Packed.read .u32 (Packed.push .u32 d v) i = Packed.read .u32 d i := by
  apply UInt64.toNat_inj.mp
  rw [Bytes.toNat_read, Bytes.toNat_read]
  apply Bytes.read_congr
  intro j hj
  exact Bytes.getElem!_push_lt _ _ _ (by simp [Width.bytes] at *; omega)

theorem read_push_end (d : ByteArray) (v : UInt64) (h : d.size % 4 = 0) :
    (Packed.read .u32 (Packed.push .u32 d v) (d.size / 4)).toNat = v.toNat % 2 ^ 32 := by
  rw [Bytes.toNat_read, show d.size / 4 * Width.u32.bytes = d.size by simp [Width.bytes]; omega]
  exact Bytes.read_push d v

/-- Appending one `(exponent, child)` pair appends it to the edge list. -/
theorem edgeList_push (e : ByteArray) (x y : UInt64) (he : e.size % 8 = 0)
    (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    edgeList (Packed.push .u32 (Packed.push .u32 e x) y) = edgeList e ++ [(x.toNat, y.toNat)] := by
  have hs : (Packed.push .u32 (Packed.push .u32 e x) y).size / 8 = e.size / 8 + 1 := by
    simp [Width.bytes]; omega
  simp only [edgeList, hs, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro k hk
    have hk := List.mem_range.mp hk
    rw [read_push_lt _ _ (by simp [Width.bytes]; omega), read_push_lt _ _ (by omega),
      read_push_lt _ _ (by simp [Width.bytes]; omega), read_push_lt _ _ (by omega)]
  · congr 2
    · rw [read_push_lt _ _ (by simp [Width.bytes]; omega),
        show 2 * (e.size / 8) = e.size / 4 by omega, read_push_end _ _ (by omega),
        Nat.mod_eq_of_lt hx]
    · rw [show 2 * (e.size / 8) + 1 = (Packed.push .u32 e x).size / 4 by simp [Width.bytes]; omega,
        read_push_end _ _ (by simp [Width.bytes]; omega), Nat.mod_eq_of_lt hy]

/-- A found edge carries the searched exponent. -/
private theorem edge_found (e : ByteArray) (x : UInt64) (count : Nat) :
    ∀ i, ReducerIndex.edge e x count i < count →
      Packed.read .u32 e (2 * ReducerIndex.edge e x count i) = x := by
  intro i
  induction h : count - i generalizing i with
  | zero =>
    intro hi
    rw [ReducerIndex.edge] at hi ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hi ⊢
    omega
  | succ d ih =>
    intro hi
    rw [ReducerIndex.edge] at hi ⊢
    by_cases hc : i < count
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hi ⊢
      by_cases hr : (Packed.read .u32 e (2 * i) == x) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at hi ⊢
        simpa using hr
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)] at hi ⊢
        exact ih (i + 1) (by omega) hi
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hi ⊢
      omega

theorem run_get (s : Workspace) : (get : Computation Workspace).run s = (.ok s, s) := rfl

theorem spend_run {limits : Limits} {a : Nat} {s s' : Workspace} {r : Except ComputeError Unit}
    (h : (Computation.spend limits a).run s = (r, s')) : Charges s s' := by
  unfold Computation.spend at h
  rw [run_bind, run_get] at h
  simp only at h
  split at h
  · cases h; exact Charges.refl _
  · cases h; exact ⟨rfl, rfl, by simp, le_refl _, rfl⟩

theorem allocate_run {limits : Limits} {a : Nat} {s s' : Workspace} {r : Except ComputeError Unit}
    (h : (Computation.allocate limits a).run s = (r, s')) : Charges s s' := by
  unfold Computation.allocate at h
  rw [run_bind, run_get] at h
  simp only at h
  split at h
  · cases h; exact Charges.refl _
  · split at h
    · cases h; exact Charges.refl _
    · cases h; exact ⟨rfl, rfl, le_refl _, by simp, rfl⟩

/-! Trie invariants maintained by the insertion loop. -/

variable {T : MonomialTable} {n : Nat} {basis : Array BasisElement}

/-- The fields of `Graph.Spec` for `Graph.ofNodes nodes`, except completeness,
together with whole edge records. -/
structure Shape (T : MonomialTable) (n : Nat) (basis : Array BasisElement)
    (nodes : Array DivisorNode) (pre : Nat → Nat → Nat) (parent : Nat → Nat) : Prop where
  pos : 0 < nodes.size
  root : nodes[0]!.depth = 0
  depth : ∀ a < nodes.size, nodes[a]!.depth ≤ n
  child : ∀ a < nodes.size, ∀ e ∈ edgeList nodes[a]!.edges, 0 < e.2 ∧ e.2 < nodes.size ∧
    parent e.2 = a ∧ nodes[e.2]!.depth = nodes[a]!.depth + 1 ∧
    (∀ i < nodes[a]!.depth, pre e.2 i = pre a i) ∧ pre e.2 nodes[a]!.depth = e.1
  nodup : ∀ a < nodes.size, ((edgeList nodes[a]!.edges).map (·.2)).Nodup
  parent : ∀ c, 0 < c → c < nodes.size → parent c < nodes.size ∧
    ∃ l, (l, c) ∈ edgeList nodes[parent c]!.edges
  reducer : ∀ a < nodes.size, ∀ r, nodes[a]!.reducer = some r → nodes[a]!.depth = n ∧
    Nonzero basis r ∧ ∀ i < n, pre a i = (T.exponent (lead basis r) i).toNat
  bytes : ∀ a < nodes.size, nodes[a]!.edges.size % 8 = 0

/-- Every nonzero basis element below `R` has a leaf with its exponents. -/
def Covers (T : MonomialTable) (n : Nat) (basis : Array BasisElement)
    (nodes : Array DivisorNode) (pre : Nat → Nat → Nat) (R : Nat) : Prop :=
  ∀ r < R, Nonzero basis r → ∃ a < nodes.size, nodes[a]!.depth = n ∧
    nodes[a]!.reducer.isSome ∧ ∀ i < n, pre a i = (T.exponent (lead basis r) i).toNat

/-- The insertion path of `L` has reached `node` at depth `k`. -/
def At (T : MonomialTable) (L : Nat) (nodes : Array DivisorNode) (pre : Nat → Nat → Nat)
    (node k : Nat) : Prop :=
  node < nodes.size ∧ nodes[node]!.depth = k ∧ ∀ i < k, pre node i = (T.exponent L i).toNat

theorem exponent_lt (T : MonomialTable) (id i : Nat) : (T.exponent id i).toNat < 2 ^ 32 :=
  Bytes.toNat_read_lt _ _ _

theorem Shape.init : Shape T n basis #[{}] (fun _ _ => 0) (fun _ => 0) where
  pos := by simp
  root := rfl
  depth a ha := by simp at ha; subst ha; exact Nat.zero_le _
  child a ha e he := by
    simp at ha; subst ha
    simp [edgeList] at he
  nodup a ha := by simp at ha; subst ha; simp [edgeList]
  parent c h0 hc := by simp at hc; omega
  reducer a ha r hr := by simp at ha; subst ha; simp at hr
  bytes a ha := by simp at ha; subst ha; rfl

theorem edgeList_empty : edgeList ({} : DivisorNode).edges = [] := rfl

/-- Creating a child of the current node for the next exponent of `L`. -/
theorem Shape.extend {nodes : Array DivisorNode} {pre : Nat → Nat → Nat} {parent : Nat → Nat}
    {node k L : Nat} (hs : Shape T n basis nodes pre parent)
    (hat : At T L nodes pre node k) (hk : k < n) (hid : nodes.size ≤ 4294967295) :
    Shape T n basis ((nodes.modify node fun m =>
        { edges := Packed.push .u32 (Packed.push .u32 m.edges (T.exponent L k)) nodes.size.toUInt64,
          reducer := m.reducer, depth := m.depth }).push { depth := k + 1 })
      (Function.update pre nodes.size fun i => (T.exponent L i).toNat)
      (Function.update parent nodes.size node) ∧
    (∀ R, Covers T n basis nodes pre R → Covers T n basis ((nodes.modify node fun m =>
        { edges := Packed.push .u32 (Packed.push .u32 m.edges (T.exponent L k)) nodes.size.toUInt64,
          reducer := m.reducer, depth := m.depth }).push { depth := k + 1 })
      (Function.update pre nodes.size fun i => (T.exponent L i).toNat) R) ∧
    At T L ((nodes.modify node fun m =>
        { edges := Packed.push .u32 (Packed.push .u32 m.edges (T.exponent L k)) nodes.size.toUInt64,
          reducer := m.reducer, depth := m.depth }).push { depth := k + 1 })
      (Function.update pre nodes.size fun i => (T.exponent L i).toNat) nodes.size (k + 1) := by
  obtain ⟨hnode, hdk, hpath⟩ := hat
  generalize hx : T.exponent L k = x
  generalize hN : (nodes.modify node fun m =>
        { edges := Packed.push .u32 (Packed.push .u32 m.edges x) nodes.size.toUInt64,
          reducer := m.reducer, depth := m.depth }).push { depth := k + 1 } = N
  generalize hP : (Function.update pre nodes.size fun i => (T.exponent L i).toNat) = P
  generalize hQ : Function.update parent nodes.size node = Q
  have hsz : N.size = nodes.size + 1 := by subst hN; simp
  have hold : ∀ a < nodes.size, N[a]! = if node = a then
      { edges := Packed.push .u32 (Packed.push .u32 nodes[a]!.edges x) nodes.size.toUInt64,
        reducer := nodes[a]!.reducer, depth := nodes[a]!.depth } else nodes[a]! := by
    intro a ha
    subst hN
    rw [getElem!_push_lt (by simpa using ha), getElem!_modify _ ha]
  have hnew : N[nodes.size]! = { depth := k + 1 } := by
    subst hN
    have := getElem!_push_eq (xs := nodes.modify node fun m =>
        { edges := Packed.push .u32 (Packed.push .u32 m.edges x) nodes.size.toUInt64,
          reducer := m.reducer, depth := m.depth }) (x := { depth := k + 1 })
    simpa using this
  have hdep : ∀ a < nodes.size, N[a]!.depth = nodes[a]!.depth := by
    intro a ha; rw [hold a ha]; split <;> rfl
  have hred : ∀ a < nodes.size, N[a]!.reducer = nodes[a]!.reducer := by
    intro a ha; rw [hold a ha]; split <;> rfl
  have hxl : x.toNat < 2 ^ 32 := hx ▸ exponent_lt T L k
  have hidn : nodes.size.toUInt64.toNat = nodes.size :=
    UInt64.toNat_ofNat_of_lt' (by
      have : UInt64.size = 18446744073709551616 := rfl
      omega)
  have hedge : ∀ a < nodes.size, edgeList N[a]!.edges = if node = a then
      edgeList nodes[a]!.edges ++ [(x.toNat, nodes.size)] else edgeList nodes[a]!.edges := by
    intro a ha
    rw [hold a ha]
    split
    · simp only
      rw [edgeList_push _ _ _ (hs.bytes a ha) hxl (by omega), hidn]
    · rfl
  have hpre : ∀ a < nodes.size, P a = pre a := by
    intro a ha; subst hP; exact Function.update_of_ne (by omega) _ _
  have hpar : ∀ a < nodes.size, Q a = parent a := by
    intro a ha; subst hQ; exact Function.update_of_ne (by omega) _ _
  have hPn : P nodes.size = fun i => (T.exponent L i).toNat := by subst hP; simp
  have hQn : Q nodes.size = node := by subst hQ; simp
  have oldkid : ∀ a < nodes.size, ∀ e ∈ edgeList nodes[a]!.edges, e.2 < nodes.size :=
    fun a ha e he => (hs.child a ha e he).2.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · omega
  · rw [hdep 0 hs.pos]; exact hs.root
  · intro a ha
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hsz ▸ ha) with ha | rfl
    · rw [hdep a ha]; exact hs.depth a ha
    · rw [hnew]; exact hk
  · intro a ha e he
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hsz ▸ ha) with ha | rfl
    · rw [hedge a ha] at he
      have old : e ∈ edgeList nodes[a]!.edges →
          0 < e.2 ∧ e.2 < N.size ∧ Q e.2 = a ∧ N[e.2]!.depth = N[a]!.depth + 1 ∧
          (∀ i < N[a]!.depth, P e.2 i = P a i) ∧ P e.2 N[a]!.depth = e.1 := by
        intro he
        obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hs.child a ha e he
        refine ⟨h0, by omega, (hpar _ h1).trans h2, ?_, ?_, ?_⟩
        · rw [hdep _ h1, hdep a ha, h3]
        · intro i hi; rw [hpre _ h1, hpre a ha]; exact h4 i (hdep a ha ▸ hi)
        · rw [hpre _ h1, hdep a ha]; exact h5
      split at he
      · rename_i hna
        subst hna
        rcases List.mem_append.mp he with he | he
        · exact old he
        · simp only [List.mem_singleton] at he
          subst he
          refine ⟨by omega, by omega, hQn, ?_, ?_, ?_⟩
          · rw [hnew, hdep node hnode, hdk]
          · intro i hi
            rw [hPn, hpre node hnode, hpath i (by rw [hdep node hnode, hdk] at hi; exact hi)]
          · rw [hPn, hdep node hnode, hdk]
            show (T.exponent L k).toNat = x.toNat
            rw [hx]
      · exact old he
    · rw [hnew, edgeList_empty] at he
      simp at he
  · intro a ha
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hsz ▸ ha) with ha | rfl
    · rw [hedge a ha]
      split
      · rw [List.map_append, List.nodup_append]
        refine ⟨hs.nodup a ha, by simp, ?_⟩
        intro c hc d hd hcd
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hd
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        have := oldkid a ha e he
        omega
      · exact hs.nodup a ha
    · rw [hnew, edgeList_empty]; simp
  · intro c h0 hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hsz ▸ hc) with hc | rfl
    · obtain ⟨h1, l, hl⟩ := hs.parent c h0 hc
      rw [hpar c hc]
      refine ⟨by omega, l, ?_⟩
      rw [hedge _ h1]
      split
      · exact List.mem_append_left _ hl
      · exact hl
    · rw [hQn]
      refine ⟨by omega, x.toNat, ?_⟩
      rw [hedge node hnode, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      simp
  · intro a ha r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hsz ▸ ha) with ha | rfl
    · rw [hred a ha] at hr
      obtain ⟨h1, h2, h3⟩ := hs.reducer a ha r hr
      refine ⟨(hdep a ha).trans h1, h2, fun i hi => ?_⟩
      rw [hpre a ha]; exact h3 i hi
    · rw [hnew] at hr; simp at hr
  · intro a ha
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hsz ▸ ha) with ha | rfl
    · rw [hold a ha]
      split
      · simp only [Bytes.size_push, Width.bytes]
        have := hs.bytes a ha
        omega
      · exact hs.bytes a ha
    · rw [hnew]; rfl
  · intro R hc r hr hnz
    obtain ⟨a, ha, h1, h2, h3⟩ := hc r hr hnz
    refine ⟨a, by omega, (hdep a ha).trans h1, (hred a ha) ▸ h2, fun i hi => ?_⟩
    rw [hpre a ha]; exact h3 i hi
  · refine ⟨by omega, by rw [hnew], fun i hi => ?_⟩
    rw [hPn]

theorem run_throw {α : Type} (e : ComputeError) (s : Workspace) :
    (throw e : Computation α).run s = (.error e, s) := rfl

/-- One coordinate of an insertion: follows or creates the edge of the next
exponent, keeping the trie invariants and charging only work and allocation. -/
theorem descend_run {limits : Limits} {L k : Nat} {nodes : Array DivisorNode} {node : Nat}
    {pre : Nat → Nat → Nat} {parent : Nat → Nat} {R : Nat} {s s' : Workspace}
    {r : Except ComputeError (ForInStep (Array DivisorNode × Nat))}
    (hs : Shape T n basis nodes pre parent) (hc : Covers T n basis nodes pre R)
    (hat : At T L nodes pre node k) (hk : k < n)
    (h : (descend limits T L k nodes node).run s = (r, s')) :
    Charges s s' ∧ ∀ st, r = .ok st → ∃ nodes' node' pre' parent',
      st = .yield (nodes', node') ∧ Shape T n basis nodes' pre' parent' ∧
      Covers T n basis nodes' pre' R ∧ At T L nodes' pre' node' (k + 1) := by
  unfold descend at h
  rw [run_bind] at h
  cases h1 : (Computation.spend limits (nodes[node]!.edges.size / 8 + 1)).run s with
  | mk r1 s1 =>
  rw [h1] at h
  have c1 := spend_run h1
  cases r1 with
  | error e => cases h; exact ⟨c1, by intro st hst; cases hst⟩
  | ok u =>
    simp only at h
    split at h
    · rename_i hj
      cases h
      refine ⟨c1, ?_⟩
      intro st hst
      cases hst
      refine ⟨nodes, _, pre, parent, rfl, hs, hc, ?_⟩
      obtain ⟨hnode, hdk, hpath⟩ := hat
      have hlabel := edge_found nodes[node]!.edges (T.exponent L k) _ 0 hj
      have he : ((Packed.read .u32 nodes[node]!.edges
            (2 * ReducerIndex.edge nodes[node]!.edges (T.exponent L k)
              (nodes[node]!.edges.size / 8) 0)).toNat,
          (Packed.read .u32 nodes[node]!.edges
            (2 * ReducerIndex.edge nodes[node]!.edges (T.exponent L k)
              (nodes[node]!.edges.size / 8) 0 + 1)).toNat) ∈ edgeList nodes[node]!.edges :=
        List.mem_map.mpr ⟨_, List.mem_range.mpr hj, rfl⟩
      obtain ⟨-, h1, -, h3, h4, h5⟩ := hs.child node hnode _ he
      simp only at h1 h3 h4 h5
      refine ⟨h1, by rw [h3, hdk], fun i hi => ?_⟩
      by_cases hik : i < k
      · rw [h4 i (hdk ▸ hik)]; exact hpath i hik
      · have : i = k := by omega
        rw [hdk] at h5
        rw [this, h5, hlabel]
    · rw [run_bind] at h
      cases h2 : (Computation.allocate limits 8).run s1 with
      | mk r2 s2 =>
      rw [h2] at h
      have c2 := c1.trans (allocate_run h2)
      cases r2 with
      | error e => cases h; exact ⟨c2, by intro st hst; cases hst⟩
      | ok u =>
        simp only at h
        split at h
        · rw [run_bind, run_throw] at h
          cases h; exact ⟨c2, by intro st hst; cases hst⟩
        · rename_i hid
          cases h
          refine ⟨c2, ?_⟩
          intro st hst
          cases hst
          obtain ⟨e1, e2, e3⟩ := hs.extend hat hk (by omega)
          exact ⟨_, _, _, _, rfl, e1, e2 R hc, e3⟩

/-- Storing a basis element at the leaf of its exponent vector. -/
theorem Shape.store {nodes : Array DivisorNode} {pre : Nat → Nat → Nat} {parent : Nat → Nat}
    {node r : Nat} (hs : Shape T n basis nodes pre parent)
    (hat : At T (lead basis r) nodes pre node n) (hr : Nonzero basis r) :
    Shape T n basis (nodes.modify node fun m => { edges := m.edges, reducer := some r, depth := m.depth })
      pre parent ∧
    ∀ R, Covers T n basis nodes pre R →
      Covers T n basis (nodes.modify node fun m => { edges := m.edges, reducer := some r, depth := m.depth })
        pre R := by
  obtain ⟨hnode, hdn, hpath⟩ := hat
  generalize hN : (nodes.modify node fun m =>
    { edges := m.edges, reducer := some r, depth := m.depth }) = N
  have hsz : N.size = nodes.size := by subst hN; simp
  have hold : ∀ a < nodes.size, N[a]! = if node = a then
      { edges := nodes[a]!.edges, reducer := some r, depth := nodes[a]!.depth } else nodes[a]! := by
    intro a ha; subst hN; rw [getElem!_modify _ ha]
  have hdep : ∀ a < nodes.size, N[a]!.depth = nodes[a]!.depth := by
    intro a ha; rw [hold a ha]; split <;> rfl
  have hedge : ∀ a < nodes.size, N[a]!.edges = nodes[a]!.edges := by
    intro a ha; rw [hold a ha]; split <;> rfl
  have hred : ∀ a < nodes.size, (nodes[a]!.reducer.isSome → N[a]!.reducer.isSome) ∧
      (∀ r', N[a]!.reducer = some r' → nodes[a]!.reducer = some r' ∨ (a = node ∧ r' = r)) := by
    intro a ha; rw [hold a ha]
    split
    · rename_i h; subst h; simp
    · exact ⟨id, fun r' h => Or.inl h⟩
  refine ⟨⟨hsz ▸ hs.pos, (hdep 0 hs.pos).trans hs.root, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha; rw [hdep a (hsz ▸ ha)]; exact hs.depth a (hsz ▸ ha)
  · intro a ha e he
    rw [hsz] at ha
    rw [hedge a ha] at he
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hs.child a ha e he
    exact ⟨h0, hsz ▸ h1, h2, by rw [hdep _ h1, hdep a ha, h3], by rw [hdep a ha]; exact h4,
      by rw [hdep a ha]; exact h5⟩
  · intro a ha; rw [hsz] at ha; rw [hedge a ha]; exact hs.nodup a ha
  · intro c h0 hc
    rw [hsz] at hc
    obtain ⟨h1, l, hl⟩ := hs.parent c h0 hc
    exact ⟨hsz ▸ h1, l, by rw [hedge _ h1]; exact hl⟩
  · intro a ha r' hr'
    rw [hsz] at ha
    rcases (hred a ha).2 r' hr' with h | ⟨rfl, rfl⟩
    · rw [hdep a ha]; exact hs.reducer a ha r' h
    · exact ⟨(hdep _ ha).trans hdn, hr, hpath⟩
  · intro a ha; rw [hsz] at ha; rw [hedge a ha]; exact hs.bytes a ha
  · intro R hc r' hr' hnz
    obtain ⟨a, ha, h1, h2, h3⟩ := hc r' hr' hnz
    exact ⟨a, hsz ▸ ha, (hdep a ha).trans h1, (hred a ha).1 h2, h3⟩

theorem lead_eq (basis : Array BasisElement) (r : Nat) :
    basis[r]!.polynomial.monomial 0 = lead basis r := rfl

/-- One basis element of the build loop. -/
theorem insert_run {context : Context} {limits : Limits} {r : Nat} {nodes : Array DivisorNode}
    {pre : Nat → Nat → Nat} {parent : Nat → Nat} {s s' : Workspace}
    {res : Except ComputeError (ForInStep (Array DivisorNode))}
    (hr : r < basis.size) (hs : Shape T context.variables basis nodes pre parent)
    (hc : Covers T context.variables basis nodes pre r)
    (h : (insert context limits basis T r nodes).run s = (res, s')) :
    Charges s s' ∧ ∀ st, res = .ok st → ∃ nodes' pre' parent', st = .yield nodes' ∧
      Shape T context.variables basis nodes' pre' parent' ∧
      Covers T context.variables basis nodes' pre' (r + 1) := by
  unfold insert at h
  dsimp only at h
  split at h
  · rename_i hz
    cases h
    refine ⟨Charges.refl _, fun st hst => ?_⟩
    cases hst
    refine ⟨nodes, pre, parent, rfl, hs, fun r' hr' hnz => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hr' | rfl
    · exact hc r' hr' hnz
    · exact absurd (by simpa using hz) hnz.2
  · rename_i hz
    rw [run_bind] at h
    cases h1 : (forIn [:context.variables] (nodes, 0) fun coordinate __s =>
        descend limits T (basis[r]!.polynomial.monomial 0) coordinate __s.1 __s.2).run s with
    | mk r1 s1 =>
    rw [h1] at h
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h1
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h1
    have inner := loop (fun coordinate (b : Array DivisorNode × Nat) =>
        descend limits T (lead basis r) coordinate b.1 b.2)
      (fun k b st => Charges s st ∧ ∃ pre parent, Shape T context.variables basis b.1 pre parent ∧
        Covers T context.variables basis b.1 pre r ∧ At T (lead basis r) b.1 pre b.2 k)
      (fun st => Charges s st) context.variables 0 (by
        intro k b st res st' _ hk ⟨cs, pre, parent, hs, hc, hat⟩ hstep
        obtain ⟨c, hok⟩ := descend_run hs hc hat (by omega) hstep
        cases res with
        | error e => exact cs.trans c
        | ok step =>
          obtain ⟨nodes', node', pre', parent', rfl, e1, e2, e3⟩ := hok _ rfl
          exact ⟨cs.trans c, pre', parent', e1, e2, e3⟩)
      (nodes, 0) s r1 s1
      ⟨Charges.refl _, pre, parent, hs, hc, hs.pos, hs.root, fun i hi => by omega⟩ h1
    cases r1 with
    | error e =>
      cases h; exact ⟨inner, fun st hst => by cases hst⟩
    | ok b =>
      obtain ⟨cs, pre, parent, hs, hc, hat⟩ := inner
      simp only [Nat.zero_add] at hat
      simp only at h
      rw [run_bind] at h
      cases h2 : (Computation.spend limits 1).run s1 with
      | mk r2 s2 =>
      rw [h2] at h
      have c2 := cs.trans (spend_run h2)
      cases r2 with
      | error e => cases h; exact ⟨c2, fun st hst => by cases hst⟩
      | ok u =>
        simp only at h
        have hnz : Nonzero basis r := ⟨hr, by simpa using hz⟩
        split at h
        · cases h
          refine ⟨c2, fun st hst => ?_⟩
          cases hst
          obtain ⟨e1, e2⟩ := hs.store hat hnz
          refine ⟨_, pre, parent, rfl, e1, fun r' hr' hnz' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hr' | rfl
          · exact e2 r hc r' hr' hnz'
          · refine ⟨b.2, by simpa using hat.1, ?_, ?_, hat.2.2⟩
            · rw [getElem!_modify _ hat.1, ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact hat.2.1
            · rw [getElem!_modify _ hat.1, ite_eq_left_of_eq_true _ _ (eq_true rfl)]; rfl
        · rename_i hold
          cases h
          refine ⟨c2, fun st hst => ?_⟩
          cases hst
          refine ⟨b.1, pre, parent, rfl, hs, fun r' hr' hnz' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hr' | rfl
          · exact hc r' hr' hnz'
          · refine ⟨b.2, hat.1, hat.2.1, ?_, hat.2.2⟩
            simp only [Bool.or_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq, not_or] at hold
            cases hb : b.1[b.2]!.reducer with
            | none => exact absurd hb hold.1
            | some _ => rfl

/-- The insertion loop of `build` produces a divisibility trie of the basis. -/
theorem nodes_run {context : Context} {limits : Limits} {s s' : Workspace}
    {r : Except ComputeError (Array DivisorNode)}
    (h : (forIn [:basis.size] (#[{}] : Array DivisorNode)
      (insert context limits basis T)).run s = (r, s')) :
    Charges s s' ∧ ∀ nodes, r = .ok nodes → ∃ pre parent,
      Shape T context.variables basis nodes pre parent ∧
      Covers T context.variables basis nodes pre basis.size := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
  have outer := loop (insert context limits basis T)
    (fun k nodes st => Charges s st ∧ ∃ pre parent,
      Shape T context.variables basis nodes pre parent ∧ Covers T context.variables basis nodes pre k)
    (fun st => Charges s st) basis.size 0 (by
      intro k b st res st' _ hk ⟨cs, pre, parent, hs, hc⟩ hstep
      obtain ⟨c, hok⟩ := insert_run (by omega) hs hc hstep
      cases res with
      | error e => exact cs.trans c
      | ok step =>
        obtain ⟨nodes', pre', parent', rfl, e1, e2⟩ := hok _ rfl
        exact ⟨cs.trans c, pre', parent', e1, e2⟩)
    #[{}] s r s' ⟨Charges.refl _, _, _, Shape.init, fun r hr => by omega⟩ h
  cases r with
  | error e => exact ⟨outer, fun _ h => by cases h⟩
  | ok nodes =>
    obtain ⟨cs, pre, parent, hs, hc⟩ := outer
    refine ⟨cs, fun nodes' h => ?_⟩
    cases h
    exact ⟨pre, parent, hs, by simpa using hc⟩

/-- `build` on success yields a divisibility trie of the nonzero basis elements
over the workspace table, with whole edge records, whose packed field is the
result of `encode` run after charging only work and allocation. -/
theorem build_spec {context : Context} {limits : Limits} {basis : Array BasisElement}
    {s s' : Workspace} {index : ReducerIndex}
    (h : (ReducerIndex.build context limits basis).run s = (.ok index, s')) :
    (Graph.ofNodes index.nodes).Valid s.table context.variables basis ∧
    (∀ a < index.nodes.size, index.nodes[a]!.edges.size % 8 = 0) ∧
    ∃ s₁, Charges s s₁ ∧
      (pack context limits index.nodes basis).run s₁ = (.ok index.packed, s') := by
  rw [build_eq, run_bind, run_get] at h
  simp only at h
  rw [run_bind] at h
  cases h1 : (forIn [:basis.size] (#[{}] : Array DivisorNode)
      (insert context limits basis s.table)).run s with
  | mk r1 s1 =>
  rw [h1] at h
  obtain ⟨c1, hok⟩ := nodes_run h1
  cases r1 with
  | error e => cases h
  | ok nodes =>
    obtain ⟨pre, parent, hs, hc⟩ := hok nodes rfl
    simp only at h
    rw [run_bind] at h
    cases h2 : (pack context limits nodes basis).run s1 with
    | mk r2 s2 =>
    rw [h2] at h
    cases r2 with
    | error e => cases h
    | ok packed =>
      simp only [run_pure] at h
      cases h
      exact ⟨⟨pre, parent, hs.pos, hs.root, hs.depth, hs.child, hs.nodup, hs.parent, hs.reducer,
        fun r hr => (hc r hr.1 hr).imp fun _ ⟨ha, hd, hsome, hpre⟩ =>
          ⟨ha, hd, hsome, fun i hi => (hpre i hi).le⟩⟩, hs.bytes, s1, c1, h2⟩

/-- Every outcome of `build` charges only work and allocation up to the final
`encode` call. -/
theorem build_pack {context : Context} {limits : Limits} {basis : Array BasisElement}
    {s s' : Workspace} {r : Except ComputeError ReducerIndex}
    (h : (ReducerIndex.build context limits basis).run s = (r, s')) :
    Charges s s' ∨ ∃ nodes s₁ r', Charges s s₁ ∧
      (pack context limits nodes basis).run s₁ = (r', s') := by
  rw [build_eq, run_bind, run_get] at h
  simp only at h
  rw [run_bind] at h
  cases h1 : (forIn [:basis.size] (#[{}] : Array DivisorNode)
      (insert context limits basis s.table)).run s with
  | mk r1 s1 =>
  rw [h1] at h
  have c1 := (nodes_run h1).1
  cases r1 with
  | error e => cases h; exact Or.inl c1
  | ok nodes =>
    simp only at h
    rw [run_bind] at h
    cases h2 : (pack context limits nodes basis).run s1 with
    | mk r2 s2 =>
    rw [h2] at h
    cases r2 with
    | error e => cases h; exact Or.inr ⟨nodes, s1, _, c1, h2⟩
    | ok packed =>
      simp only [run_pure] at h
      cases h
      exact Or.inr ⟨nodes, s1, _, c1, h2⟩

/-- info: 'HexGroebnerTheory.Refines.Index.build_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms build_spec

/-- info: 'HexGroebnerTheory.Refines.Index.build_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms build_pack

end HexGroebnerTheory.Refines.Index