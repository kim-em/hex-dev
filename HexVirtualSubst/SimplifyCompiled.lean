/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Simplify

@[expose] public section

/-!
The compiled simplifier.

The `@[csimp]` lemma `go_eq_goC` makes compiled code for `Simplify.go` run `goC`.
`Formula.simplify` (`HexVirtualSubst.SimplifyTree`) compiles to `go`, and so to `goC`; it
reduces in the kernel through `Simplify.Tree.goImpl`. The reference `go` is in
`HexVirtualSubst.Simplify`.

`go` combines each chain from the simplified children, flattening a child that is a chain
of the same connective into its children. When simplification repeatedly exposes a
growing chain, as in `(((a₀ ∧ ⊤) ∨ a₁) ∧ ⊤) ∨ a₂ …`, every level flattens and collects the
whole chain below it again, `Θ(f²)` child visits for `f` nodes.

`goC` instead returns a chain that may still grow as its collect state (`St`): the literal
table and the other children, each a `KeySeq` in order of first occurrence, every other
child held with its hash (`Key`). A parent chain of the same connective merges that state
into its own, adding the smaller state to the larger, and a parent of the other connective
whose only child that is not its unit is such a chain returns it unchanged. Every other
chain is written out as `go` builds it, with its hash computed from those of its children.
A written-out chain is collected again only when a parent of the other connective reduces
two equal children to it and a later parent flattens it, which the discarded copy pays for.

A merge moves at most as many entries as the input added below its smaller side, so a
formula of `f` nodes causes `O(f log f)` moves, each an `O(log f)` ordered-map operation and
an expected amortized constant number of hash-map operations. Hashing a moved literal's
polynomial, and comparing keys on a hash-map hit, cost time linear in the polynomial or
formula involved, and a polynomial may move at every merge. Counting those costs, and the
normalization of each atom that `go` also does, separately, simplification takes expected
amortized `O(f log² f)` time. On a chain that grows by a child per level, at either end, or
that alternates connectives, with polynomials of bounded size, each level costs expected
amortized `O(log f)`, `O(f log f)` in all: the extra factor comes only from balanced merges
of two large states, and a merge of sizes `m ≤ n` in `O(m log (n/m + 1))` would remove it.

Collect states cost more than `go`'s lists on short chains, so a chain whose input has at
most `small` nodes (`fits`) is simplified as `go` does (`goShort`): `O(small²)` child visits
plus the cost of `combine`. Below a larger chain its result is hashed when it is built, and
a parent of the same connective flattens it and hashes its parts again, each at a cost
linear in the result's nodes and atom terms; a formula of at most `small` nodes is simplified
by `goShort` alone. Testing a larger chain visits `small + 1` nodes,
`O(small · f)` in all. -/

namespace Hex.VirtualSubst

open Hex.RealFormula

namespace Simplify

/-- The constant `join conj` drops. -/
def unit (conj : Bool) : Formula := if conj then .tt else .ff

/-- The constant `join conj` returns as soon as it is a child. -/
def zero (conj : Bool) : Formula := if conj then .ff else .tt

/-- The combined condition of two literals on one polynomial in a chain. -/
def comb (conj : Bool) (t s : SignSet) : SignSet := if conj then t.inter s else t.union s

/-- The condition whose literal is `zero conj`. -/
def zsign (conj : Bool) : SignSet := if conj then ⟨false, false, false⟩ else ⟨true, true, true⟩

/-- The condition whose literal is `unit conj`. -/
def usign (conj : Bool) : SignSet := if conj then ⟨true, true, true⟩ else ⟨false, false, false⟩

/-- Whether a formula is an atom. -/
def isAtom : Formula → Bool
  | .atom .. => true
  | _ => false

/-- The connective applied to a list of children. -/
def build (conj : Bool) : List Formula → Formula
  | [] => unit conj
  | [φ] => φ
  | φ :: ψ :: φs => node conj φ (build conj (ψ :: φs))

/-- Combining `φ` with `unit conj` on the right, by `mkAnd` or `mkOr` as `conj` selects,
gives `φ`. -/
theorem mk_unit (conj : Bool) (φ : Formula) :
    (if conj then mkAnd φ (unit conj) else mkOr φ (unit conj)) = φ := by
  cases conj <;> cases φ <;> rfl

/-- Combining `unit conj` with `φ` on the right, by `mkAnd` or `mkOr` as `conj` selects,
gives `φ`. -/
theorem unit_mk (conj : Bool) (φ : Formula) :
    (if conj then mkAnd (unit conj) φ else mkOr (unit conj) φ) = φ := by
  cases conj <;> cases φ <;> rfl

/-- Combining `zero conj` with any `φ` on the right, by `mkAnd` or `mkOr` as `conj` selects,
gives `zero conj`. -/
theorem zero_mk (conj : Bool) (φ : Formula) :
    (if conj then mkAnd (zero conj) φ else mkOr (zero conj) φ) = zero conj := by
  cases conj <;> cases φ <;> rfl

/-- Combining any `φ` with `zero conj` on the right, by `mkAnd` or `mkOr` as `conj` selects,
gives `zero conj`. -/
theorem mk_zero (conj : Bool) (φ : Formula) :
    (if conj then mkAnd φ (zero conj) else mkOr φ (zero conj)) = zero conj := by
  cases conj <;> cases φ <;> rfl

/-- For non-constant `φ` and `ψ`, `mkAnd φ ψ` or `mkOr φ ψ`, as `conj` selects, is
`node conj φ ψ`. -/
theorem mk_node (conj : Bool) {φ ψ : Formula} (hφ : isConst φ = false) (hψ : isConst ψ = false) :
    (if conj then mkAnd φ ψ else mkOr φ ψ) = node conj φ ψ := by
  cases conj <;> cases φ <;> cases ψ <;>
    first | rfl | (simp [isConst] at hφ hψ)

/-- `join conj (φ :: φs)` is `φ` combined with `join conj φs` by `mkAnd` or `mkOr`, as `conj`
selects, also when `φs` is empty. -/
theorem join_cons (conj : Bool) (φ : Formula) :
    ∀ φs, join conj (φ :: φs) = if conj then mkAnd φ (join conj φs) else mkOr φ (join conj φs)
  | [] => (mk_unit conj φ).symm
  | _ :: _ => by cases conj <;> rfl

/-- Removing the children equal to `unit conj` does not change `join conj`. -/
theorem join_filter (conj : Bool) :
    ∀ l : List Formula, join conj (l.filter (· != unit conj)) = join conj l
  | [] => rfl
  | φ :: l => by
    rw [List.filter_cons]
    by_cases h : φ = unit conj
    · rw [ite_eq_right (by simp [h]), join_filter conj l, join_cons, h, unit_mk]
    · rw [ite_eq_left (by simpa using h), join_cons, join_cons, join_filter conj l]

/-- `join conj l` is `zero conj` when `zero conj` is a child. -/
theorem join_zero (conj : Bool) :
    ∀ l : List Formula, zero conj ∈ l → join conj l = zero conj
  | [], h => nomatch h
  | φ :: l, h => by
    rw [join_cons]
    by_cases hφ : φ = zero conj
    · rw [hφ, zero_mk]
    · have : zero conj ∈ l := (List.mem_cons.mp h).resolve_left fun e => hφ e.symm
      rw [join_zero conj l this, mk_zero]

/-- `build conj l` of a nonempty list of non-constant formulas is not a constant. -/
theorem isConst_build (conj : Bool) :
    ∀ l : List Formula, l ≠ [] → (∀ φ ∈ l, isConst φ = false) → isConst (build conj l) = false
  | [], h, _ => absurd rfl h
  | [φ], _, h => h φ (.head _)
  | φ :: ψ :: l, _, _ => by cases conj <;> rfl

/-- On a list of non-constant formulas, `join conj` is `build conj`. -/
theorem join_build (conj : Bool) :
    ∀ l : List Formula, (∀ φ ∈ l, isConst φ = false) → join conj l = build conj l
  | [], _ => rfl
  | [φ], _ => rfl
  | φ :: ψ :: l, h => by
    rw [join_cons, join_build conj (ψ :: l) fun x hx => h x (.tail _ hx)]
    exact mk_node conj (h φ (.head _))
      (isConst_build conj (ψ :: l) (List.cons_ne_nil _ _) fun x hx => h x (.tail _ hx))

/-- `parts conj φ acc` of a formula that is not a node of the connective is `φ :: acc`. -/
theorem parts_leaf (conj : Bool) {φ : Formula} (h : isNode conj φ = false) (acc : List Formula) :
    parts conj φ acc = φ :: acc := by
  cases φ <;> cases conj <;> first | rfl | (simp [isNode] at h)

/-- The parts of a node are the flattened parts of its left operand, then those of its right
operand, followed by `acc`. -/
theorem parts_node (conj : Bool) (φ ψ : Formula) (acc : List Formula) :
    parts conj (node conj φ ψ) acc = parts conj φ (parts conj ψ acc) := by
  cases conj <;> rfl

/-- The parts of `build conj l`, for a nonempty `l` of formulas that are not nodes of the
connective, are `l` itself, prepended to `acc`. -/
theorem parts_build (conj : Bool) :
    ∀ l : List Formula, l ≠ [] → (∀ φ ∈ l, isNode conj φ = false) → ∀ acc,
      parts conj (build conj l) acc = l ++ acc
  | [], h, _, _ => absurd rfl h
  | [φ], _, h, acc => parts_leaf conj (h φ (.head _)) acc
  | φ :: ψ :: l, _, h, acc => by
    rw [build, parts_node, parts_build conj (ψ :: l) (List.cons_ne_nil _ _)
      (fun x hx => h x (.tail _ hx)), parts_leaf conj (h φ (.head _))]
    rfl

/-- `parts conj φ acc` is `parts conj φ []` followed by `acc`. -/
theorem parts_acc (conj : Bool) :
    ∀ (φ : Formula) (acc : List Formula), parts conj φ acc = parts conj φ [] ++ acc
  | .and p q, acc => by
    cases conj
    · rfl
    · simp only [parts, ite_true]
      rw [parts_acc true p, parts_acc true q, parts_acc true p (parts true q []),
        List.append_assoc]
  | .or p q, acc => by
    cases conj
    · simp only [parts, Bool.not_false, ite_true]
      rw [parts_acc false p, parts_acc false q, parts_acc false p (parts false q []),
        List.append_assoc]
    · rfl
  | .atom _ _, _ | .tt, _ | .ff, _ | .not _, _ | .iff _ _, _ => rfl

/-- Every element of `parts conj φ acc` is in `acc` or is not a node of the connective. -/
theorem isNode_parts (conj : Bool) :
    ∀ (φ : Formula) (acc : List Formula) (ψ : Formula), ψ ∈ parts conj φ acc →
      ψ ∈ acc ∨ isNode conj ψ = false
  | .and p q, acc, ψ, h => by
    cases conj
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr rfl
      · exact .inl h
    · simp only [parts, ite_true] at h
      rcases isNode_parts true p _ ψ h with h | h
      · exact isNode_parts true q acc ψ h
      · exact .inr h
  | .or p q, acc, ψ, h => by
    cases conj
    · simp only [parts, Bool.not_false, ite_true] at h
      rcases isNode_parts false p _ ψ h with h | h
      · exact isNode_parts false q acc ψ h
      · exact .inr h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr rfl
      · exact .inl h
  | .atom _ _, acc, ψ, h | .tt, acc, ψ, h | .ff, acc, ψ, h | .not _, acc, ψ, h
  | .iff _ _, acc, ψ, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr (by cases conj <;> rfl)
    · exact .inl h

/-- The collect state of a chain, as lists: the literal entries and the other children
except `unit conj`, each in order of first occurrence. -/
structure Col where
  /-- The literal entries: each atom polynomial with the combined condition on it. -/
  lits : List (ListPoly × SignSet)
  /-- The ordered list of other child formulas, each paired with `()`. -/
  oth : List (Formula × Unit)

/-- Add a child to a collect state. -/
def Col.step (conj : Bool) (c : Col) : Formula → Col
  | .atom p k => ⟨KeySeq.pushL (comb conj) c.lits p (SignSet.ofCmp k), c.oth⟩
  | φ => if φ = unit conj then c else ⟨c.lits, KeySeq.pushL (fun a _ => a) c.oth φ ()⟩

/-- The children of the combined chain. -/
def Col.items (c : Col) : List Formula := c.lits.map (fun e => e.2.atom e.1) ++ c.oth.map (·.1)

/-- The combined chain. -/
def Col.out (conj : Bool) (c : Col) : Formula := join conj c.items

/-- `Col.step` of an atom pushes its polynomial and condition into the literal entries,
combining by `comb conj`. -/
theorem Col.step_atom (conj : Bool) (c : Col) (p : ListPoly) (k : Cmp) :
    c.step conj (.atom p k) = ⟨KeySeq.pushL (comb conj) c.lits p (SignSet.ofCmp k), c.oth⟩ := rfl

/-- `Col.step` of a child that is not an atom leaves the state unchanged if the child is
`unit conj`, and otherwise pushes it into the other children. -/
theorem Col.step_other (conj : Bool) (c : Col) {φ : Formula} (h : isAtom φ = false) :
    c.step conj φ =
      if φ = unit conj then c else ⟨c.lits, KeySeq.pushL (fun a _ => a) c.oth φ ()⟩ := by
  cases φ <;> first | rfl | (simp [isAtom] at h)

/-- `collect` of a list headed by a child that is not an atom adds that child to `others`
unless it already occurs there. -/
theorem collect_other (conj : Bool) {φ : Formula} (h : isAtom φ = false) (i : Nat) (cs : List Formula)
    (t : Lits) (others : List Formula) :
    collect conj i (φ :: cs) t others =
      collect conj (i + 1) cs t (if others.any (· == φ) then others else φ :: others) := by
  cases φ <;> first | rfl | (simp [isAtom] at h)

/-- If `f` takes pairwise distinct values on `l`, then `f` is injective on the elements of
`l`. -/
theorem eq_of_pairwise_ne {α γ : Type} {f : α → γ} :
    ∀ {l : List α}, l.Pairwise (fun a b => f a ≠ f b) → ∀ {x y : α}, x ∈ l → y ∈ l →
      f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: l, h, x, y, hx, hy, e => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with h1 | h1 <;> rcases List.mem_cons.mp hy with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd e (h.1 y h2)
    · subst h2; exact absurd e.symm (h.1 x h1)
    · exact eq_of_pairwise_ne h.2 h1 h2 e

/-- `byPosition` of a sorted literal list is the strictly position-ordered list with the
same entries. -/
theorem byPosition_eq {L M : List Entry} (hL : Lits.Sorted L)
    (hM : M.Pairwise fun a b => a.1 < b.1) (h : ∀ e, e ∈ L ↔ e ∈ M) : byPosition L = M := by
  rw [byPosition_eq_byPositionImpl, byPositionImpl]
  have hperm := List.mergeSort_perm L (fun a b => decide (a.1 ≤ b.1))
  have hnd : L.Nodup := hL.imp fun {a b} hab e => by subst e; exact Lits.ne_of_lt hab rfl
  have hsorted := List.pairwise_mergeSort (le := fun a b : Entry => decide (a.1 ≤ b.1))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L
  have hM' : M.Pairwise fun a b => a.1 ≠ b.1 := hM.imp fun h => Nat.ne_of_lt h
  apply ListPoly.eq_of_pairwise (r := fun a b : Entry => a.1 < b.1)
    (fun a b h h' => by omega) _ hM
  · intro x; rw [hperm.mem_iff, h]
  · refine (hsorted.and (hperm.nodup_iff.mpr hnd)).imp_of_mem fun {a b} ha hb hab => ?_
    obtain ⟨hab, hne⟩ := hab
    simp only [decide_eq_true_eq] at hab
    rcases Nat.lt_or_eq_of_le hab with hlt | heq
    · exact hlt
    · exact absurd (eq_of_pairwise_ne hM' ((h a).mp (hperm.mem_iff.mp ha))
        ((h b).mp (hperm.mem_iff.mp hb)) heq) hne

/-- The entries of the literal table after one literal, positioned. -/
theorem collect_lit (conj : Bool) (i : Nat) (t : Lits) (c : Col) (M : List Entry) (p : ListPoly)
    (s : SignSet) (h₁ : Lits.Sorted (t.toList [])) (h₂ : ∀ e, e ∈ t.toList [] ↔ e ∈ M)
    (h₃ : M.Pairwise (fun a b => a.1 < b.1)) (h₄ : ∀ e ∈ M, e.1 < i) (h₅ : c.lits = M.map (·.2))
    (h₆ : KeySeq.Distinct c.lits) :
    ∃ M' : List Entry, (∀ e, e ∈ (t.add conj i p s).toList [] ↔ e ∈ M') ∧
      M'.map (·.2) = KeySeq.pushL (comb conj) c.lits p s ∧
      M'.Pairwise (fun a b => a.1 < b.1) ∧ (∀ e ∈ M', e.1 < i + 1) := by
  have hdM : M.Pairwise fun a b => a.2.1 ≠ b.2.1 := by
    have := h₆; rw [h₅, KeySeq.Distinct, List.pairwise_map] at this; exact this
  have hadd := Lits.toList_add conj i p s t h₁
  cases hlk : c.lits.lookup p with
  | none =>
    have hno : ∀ e ∈ M, e.2.1 ≠ p := fun e he hp =>
      (KeySeq.lookup_none_iff.mp hlk) e.2 (by rw [h₅]; exact List.mem_map_of_mem he) hp
    refine ⟨M ++ [(i, p, s)], fun e => ?_, ?_, ?_, ?_⟩
    · rw [hadd, Lits.mem_insertList conj i p s (t.toList []) none h₁ (fun v => by
        constructor
        · intro h; exact nomatch h
        · intro hv; exact absurd rfl (hno _ ((h₂ _).mp hv)))]
      rw [List.mem_append, List.mem_singleton, h₂]
      obtain ⟨a, b, d⟩ := e
      simp only [Prod.mk.injEq]
      constructor
      · rintro (⟨-, h⟩ | ⟨rfl, rfl, rfl⟩)
        · exact .inl h
        · exact .inr ⟨rfl, rfl, rfl⟩
      · rintro (h | ⟨rfl, rfl, rfl⟩)
        · exact .inl ⟨hno _ h, h⟩
        · exact .inr ⟨rfl, rfl, rfl⟩
    · simp only [KeySeq.pushL, hlk]
      rw [h₅, List.map_append, List.map_singleton]
    · rw [List.pairwise_append]
      refine ⟨h₃, by simp, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb; exact h₄ a ha
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact Nat.lt_succ_of_lt (h₄ e he)
      · rw [List.mem_singleton] at he; subst he; exact Nat.lt_succ_self i
  | some a =>
    have hpa : (p, a) ∈ c.lits := (KeySeq.lookup_some_iff h₆).mp hlk
    rw [h₅] at hpa
    obtain ⟨⟨j₀, p₀, a₀⟩, he₀, he₀2⟩ := List.mem_map.mp hpa
    simp only [Prod.mk.injEq] at he₀2
    obtain ⟨rfl, rfl⟩ := he₀2
    let g : Entry → Entry := fun e => if e.2.1 = p₀ then (e.1, p₀, comb conj e.2.2 s) else e
    have hg1 : ∀ e, (g e).1 = e.1 := fun e => by
      by_cases h : e.2.1 = p₀ <;> simp [g, h]
    have huniq : ∀ x ∈ M, x.2.1 = p₀ → x = (j₀, p₀, a₀) := fun x hx hp =>
      eq_of_pairwise_ne hdM hx he₀ hp
    refine ⟨M.map g, fun e => ?_, ?_, ?_, ?_⟩
    · rw [hadd, Lits.mem_insertList conj i p₀ s (t.toList []) (some (j₀, a₀)) h₁ (fun v => by
        rw [h₂]
        constructor
        · intro h; obtain rfl := Option.some.inj h; exact he₀
        · intro hv
          obtain ⟨v₁, v₂⟩ := v
          have := huniq _ hv rfl
          simp only [Prod.mk.injEq, true_and] at this
          rw [this.1, this.2])]
      rw [h₂, List.mem_map]
      obtain ⟨a, b, d⟩ := e
      simp only [Prod.mk.injEq]
      constructor
      · rintro (⟨hb, h⟩ | ⟨hb, h1, h2⟩)
        · refine ⟨(a, b, d), h, ?_⟩
          simp [g, hb]
        · refine ⟨(j₀, p₀, a₀), he₀, ?_⟩
          rw [hb, h1, h2]
          simp [g, comb]
      · rintro ⟨⟨x, y, w⟩, hx, he⟩
        by_cases hy : y = p₀
        · have := huniq _ hx hy
          simp only [Prod.mk.injEq] at this
          simp only [g, hy, ite_true, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact .inr ⟨rfl, this.1, by rw [this.2.2]; rfl⟩
        · simp only [g, hy, ite_false, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact .inl ⟨hy, hx⟩
    · simp only [KeySeq.pushL, hlk]
      rw [h₅, List.map_map, List.map_map]
      apply List.map_congr_left
      intro e _
      simp only [Function.comp_apply]
      by_cases he : e.2.1 = p₀
      · rw [KeySeq.bump_of_eq _ _ he]
        simp [g, he]
      · rw [KeySeq.bump_of_ne _ _ he]
        simp [g, he]
    · rw [List.pairwise_map]
      exact h₃.imp fun h => by rw [hg1, hg1]; exact h
    · intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      rw [hg1]; exact Nat.lt_succ_of_lt (h₄ x hx)

/-- The other children after one child that is not an atom. -/
theorem collect_others (conj : Bool) (others : List Formula) (c : Col) {φ : Formula}
    (hφ : isAtom φ = false) (h₇ : others.reverse.filter (· != unit conj) = c.oth.map (·.1)) :
    (if others.any (· == φ) then others else φ :: others).reverse.filter (· != unit conj) =
      (c.step conj φ).oth.map (·.1) := by
  rw [Col.step_other conj c hφ]
  by_cases hu : φ = unit conj
  · rw [ite_eq_left hu]
    split
    · exact h₇
    · rw [List.reverse_cons, List.filter_append, h₇]
      simp [hu]
  · rw [ite_eq_right hu]
    have hiff : others.any (· == φ) = (c.oth.lookup φ).isSome := by
      rw [Bool.eq_iff_iff, List.any_eq_true, KeySeq.lookup_isSome_iff]
      constructor
      · rintro ⟨x, hx, he⟩
        have hx' : φ ∈ c.oth.map (·.1) := by
          rw [← h₇, List.mem_filter, List.mem_reverse]
          rw [beq_iff_eq] at he; subst he
          exact ⟨hx, by simpa using hu⟩
        obtain ⟨e, he₂, he₃⟩ := List.mem_map.mp hx'
        exact ⟨e, he₂, he₃⟩
      · rintro ⟨e, he, rfl⟩
        have : e.1 ∈ others.reverse.filter (· != unit conj) := by
          rw [h₇]; exact List.mem_map_of_mem he
        exact ⟨e.1, List.mem_reverse.mp (List.mem_filter.mp this).1, beq_iff_eq.mpr rfl⟩
    cases hl : c.oth.lookup φ with
    | none =>
      rw [hl] at hiff
      rw [ite_eq_right (by rw [hiff]; exact Bool.false_ne_true), List.reverse_cons, List.filter_append,
        h₇]
      simp only [KeySeq.pushL, hl, List.map_append, List.map_singleton]
      simp [hu]
    | some _ =>
      rw [hl] at hiff
      rw [ite_eq_left (by rw [hiff]; rfl), h₇]
      simp only [KeySeq.pushL, hl, List.map_map]
      apply List.map_congr_left
      intro e _
      exact (KeySeq.bump_fst _ _ _ e).symm

/-- The kernel collector, with the literal entries positioned by `M`, against `Col.step`. -/
theorem collect_col (conj : Bool) :
    ∀ (cs : List Formula) (i : Nat) (t : Lits) (others : List Formula) (c : Col) (M : List Entry),
      Lits.Sorted (t.toList []) → (∀ e, e ∈ t.toList [] ↔ e ∈ M) →
      M.Pairwise (fun a b => a.1 < b.1) → (∀ e ∈ M, e.1 < i) → c.lits = M.map (·.2) →
      KeySeq.Distinct c.lits → others.reverse.filter (· != unit conj) = c.oth.map (·.1) →
      ∃ M' : List Entry, Lits.Sorted ((collect conj i cs t others).1.toList []) ∧
        (∀ e, e ∈ (collect conj i cs t others).1.toList [] ↔ e ∈ M') ∧
        M'.Pairwise (fun a b => a.1 < b.1) ∧ (cs.foldl (Col.step conj) c).lits = M'.map (·.2) ∧
        (collect conj i cs t others).2.reverse.filter (· != unit conj) =
          (cs.foldl (Col.step conj) c).oth.map (·.1)
  | [], _, _, _, _, M, h₁, h₂, h₃, _, h₅, _, h₇ => ⟨M, h₁, h₂, h₃, h₅, h₇⟩
  | φ :: cs, i, t, others, c, M, h₁, h₂, h₃, h₄, h₅, h₆, h₇ => by
    rw [List.foldl_cons]
    cases hφ : isAtom φ
    · rw [collect_other conj hφ]
      refine collect_col conj cs (i + 1) t _ (c.step conj φ) M h₁ h₂ h₃
        (fun e he => Nat.lt_succ_of_lt (h₄ e he)) ?_ ?_ (collect_others conj others c hφ h₇)
      · rw [Col.step_other conj c hφ]; split
        · exact h₅
        · exact h₅
      · rw [Col.step_other conj c hφ]; split
        · exact h₆
        · exact h₆
    · obtain ⟨p, k, rfl⟩ : ∃ p k, φ = .atom p k := by
        cases φ <;> first | exact ⟨_, _, rfl⟩ | (simp [isAtom] at hφ)
      obtain ⟨M', hmem, hlits, hsorted, hbound⟩ :=
        collect_lit conj i t c M p (SignSet.ofCmp k) h₁ h₂ h₃ h₄ h₅ h₆
      have hs' : Lits.Sorted ((t.add conj i p (SignSet.ofCmp k)).toList []) := by
        rw [Lits.toList_add conj i p _ t h₁]; exact Lits.sorted_insertList _ _ _ _ _ h₁
      exact collect_col conj cs (i + 1) _ others (c.step conj (.atom p k)) M' hs' hmem hsorted
        hbound (by rw [Col.step_atom]; exact hlits.symm)
        (by rw [Col.step_atom]; exact KeySeq.distinct_pushL _ h₆ _ _)
        (by rw [Col.step_atom]; exact h₇)

/-- `combine` is the combined chain of the collect state. -/
theorem combine_eq_out (conj : Bool) (cs : List Formula) :
    combine conj cs = (cs.foldl (Col.step conj) ⟨[], []⟩).out conj := by
  rw [combine_eq_combineLits]
  obtain ⟨M', hs, hmem, hM', hlits, hoth⟩ := collect_col conj cs 0 .leaf [] ⟨[], []⟩ []
    (by simp [Lits.toList]) (by simp [Lits.toList]) List.Pairwise.nil (by simp) rfl
    List.Pairwise.nil rfl
  simp only [combineLits]
  rcases hc : collect conj 0 cs .leaf [] with ⟨t, o⟩
  rw [hc] at hs hmem hoth
  simp only at hs hmem hoth ⊢
  have hO : ((cs.foldl (Col.step conj) ⟨[], []⟩).oth.map (·.1)).filter (· != unit conj) =
      (cs.foldl (Col.step conj) ⟨[], []⟩).oth.map (·.1) := by
    rw [← hoth, List.filter_filter]
    apply List.filter_congr
    intro x _
    rw [Bool.and_self]
  have e1 : ∀ A : List Formula, join conj (A ++ o.reverse) =
      join conj (A ++ (cs.foldl (Col.step conj) ⟨[], []⟩).oth.map (·.1)) := fun A => by
    rw [← join_filter conj (A ++ o.reverse), ← join_filter conj (A ++ _), List.filter_append,
      List.filter_append, hoth, hO]
  rw [byPosition_eq hs hM' hmem, e1, Col.out, Col.items, hlits, List.map_map]
  rfl


/-- `zsign conj` is absorbing on the left for `comb conj`. -/
theorem comb_zsign (conj : Bool) (b : SignSet) : comb conj (zsign conj) b = zsign conj := by
  cases conj <;> rfl

/-- `zsign conj` is absorbing on the right for `comb conj`. -/
theorem comb_zsign' (conj : Bool) (a : SignSet) : comb conj a (zsign conj) = zsign conj := by
  cases conj <;> obtain ⟨_ | _, _ | _, _ | _⟩ := a <;> rfl

/-- If `a` is not `usign conj`, then neither is `comb conj a b`. -/
theorem comb_ne_usign (conj : Bool) {a : SignSet} (b : SignSet) (h : a ≠ usign conj) :
    comb conj a b ≠ usign conj := by
  revert h
  cases conj <;> obtain ⟨_ | _, _ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _, _ | _⟩ := b <;> decide

/-- The condition `SignSet.ofCmp k` of a comparison is never `usign conj`. -/
theorem ofCmp_ne_usign (conj : Bool) (k : Cmp) : SignSet.ofCmp k ≠ usign conj := by
  cases conj <;> cases k <;> decide

/-- The literal of the condition `zsign conj` is `zero conj`. -/
theorem atom_zsign (conj : Bool) (p : ListPoly) : (zsign conj).atom p = zero conj := by
  cases conj <;> rfl

/-- A condition `s` other than `zsign conj` and `usign conj` gives the atom `.atom p k` of a
comparison `k` with `SignSet.ofCmp k = s`. -/
theorem atom_of (conj : Bool) {s : SignSet} (h₁ : s ≠ zsign conj) (h₂ : s ≠ usign conj)
    (p : ListPoly) : ∃ k, s.atom p = .atom p k ∧ SignSet.ofCmp k = s := by
  cases conj <;> obtain ⟨_ | _, _ | _, _ | _⟩ := s <;>
    first | exact ⟨_, rfl, rfl⟩ | (simp [zsign, usign] at h₁ h₂)

/-- A constant is `unit conj` or `zero conj`. -/
theorem isConst_eq (conj : Bool) {φ : Formula} (h : isConst φ = true) :
    φ = unit conj ∨ φ = zero conj := by
  cases φ <;> cases conj <;> simp_all [isConst, unit, zero]

/-- `build conj l` of a list of at least two formulas is a node of the connective. -/
theorem build_node (conj : Bool) {l : List Formula} (h : 2 ≤ l.length) :
    ∃ a b, build conj l = node conj a b := by
  match l, h with
  | a :: b :: r, _ => exact ⟨a, build conj (b :: r), rfl⟩

/-- A node of the other connective `c ≠ conj` is not a node of `conj`, not an atom, and not
`unit conj`. -/
theorem isNode_node {c conj : Bool} (h : c ≠ conj) (a b : Formula) :
    isNode conj (node c a b) = false ∧ isAtom (node c a b) = false ∧ node c a b ≠ unit conj := by
  cases c <;> cases conj <;> simp_all [isNode, isAtom, node, unit]

/-- `hashFormula` of the literal of an entry of the literal table. -/
def hashLit (e : ListPoly × SignSet) : UInt64 :=
  match e.2.neg, e.2.zero, e.2.pos with
  | false, false, false => 11
  | true, true, true => 7
  | false, true, false => mixHash (hash e.1) 1
  | true, false, true => mixHash (hash e.1) 2
  | true, false, false => mixHash (hash e.1) 3
  | true, true, false => mixHash (hash e.1) 4
  | false, false, true => mixHash (hash e.1) 5
  | false, true, true => mixHash (hash e.1) 6

/-- `hashLit e` is `hashFormula` of the literal `e.2.atom e.1`. -/
theorem hashLit_eq (e : ListPoly × SignSet) : hashLit e = hashFormula (e.2.atom e.1) := by
  obtain ⟨p, ⟨_ | _, _ | _, _ | _⟩⟩ := e <;> rfl

/-- A formula with its hash and its node count, computed from those of its parts. -/
structure Key where
  /-- The stored hash, with a zero placeholder for atom keys made by `leafKey`. -/
  h : UInt64
  /-- The formula carried by the key alongside its stored hash and node count. -/
  f : Formula
  /-- The stored node count. `key φ` stores `Formula.nodeCount φ` here. -/
  n : Nat

/-- Keys are compared by hash, node count and then `Formula.eqv`, at bounded native stack. -/
instance : BEq Key := ⟨fun a b => a.h == b.h && a.n == b.n && Formula.eqv a.f b.f⟩

/-- Equality of keys under `==` is equality. -/
instance : LawfulBEq Key where
  rfl {a} := by simp [BEq.beq, Formula.eqv_iff]
  eq_of_beq {a b} h := by
    obtain ⟨ha, fa, na⟩ := a
    obtain ⟨hb, fb, nb⟩ := b
    simp only [BEq.beq, Bool.and_eq_true, Formula.eqv_iff] at h
    obtain ⟨⟨hh, hn⟩, hf⟩ := h
    simp_all

instance : Hashable Key := ⟨Key.h⟩

/-- `φ` with its hash and its node count. -/
def key (φ : Formula) : Key := ⟨hashFormula φ, φ, Formula.nodeCount φ⟩

/-- `key` is injective. -/
theorem key_inj (a b : Formula) (h : key a = key b) : a = b := congrArg Key.f h

/-- `φ` with its hash, except that an atom, which a chain keeps in its literal table,
gets none. -/
def leafKey (φ : Formula) : Key :=
  match φ with
  | .atom p c => ⟨0, .atom p c, 1⟩
  | φ => key φ

/-- The formula of `leafKey φ` is `φ`. -/
theorem leafKey_f (φ : Formula) : (leafKey φ).f = φ := by
  cases φ <;> rfl

/-- If `φ` is not an atom, then `leafKey φ` is `key φ`. -/
theorem leafKey_good (φ : Formula) :
    isAtom (leafKey φ).f = false → leafKey φ = key (leafKey φ).f := by
  cases φ with
  | atom => intro h; simp [leafKey, isAtom] at h
  | _ => intro _; rfl

/-- `Formula.nodeCount` of `build conj l` from the node counts of `l`, read in order. -/
def countBuild : List Nat → Nat
  | [] => 1
  | x :: xs => xs.foldl (fun a y => a + 1 + y) x

/-- Folding `fun a y => a + 1 + y` from `c + b` gives `c` plus the fold from `b`. -/
theorem foldl_count (c : Nat) :
    ∀ (xs : List Nat) (b : Nat),
      xs.foldl (fun a y => a + 1 + y) (c + b) = c + xs.foldl (fun a y => a + 1 + y) b
  | [], _ => rfl
  | x :: xs, b => by
    simp only [List.foldl_cons]
    rw [show c + b + 1 + x = c + (b + 1 + x) by omega, foldl_count c xs]

/-- `countBuild` of the node counts of `l` is the node count of `build conj l`. -/
theorem countBuild_map (conj : Bool) :
    ∀ l : List Formula, countBuild (l.map Formula.nodeCount) = Formula.nodeCount (build conj l)
  | [] => by cases conj <;> rfl
  | [_] => rfl
  | φ :: ψ :: l => by
    have ih := countBuild_map conj (ψ :: l)
    simp only [List.map_cons, countBuild, List.foldl_cons] at ih ⊢
    rw [show Formula.nodeCount φ + 1 + Formula.nodeCount ψ =
      (Formula.nodeCount φ + 1) + Formula.nodeCount ψ from rfl, foldl_count, ih, build]
    cases conj <;> simp [node, Formula.nodeCount] <;> omega

/-- `hashFormula` of `build conj l` from the hashes of `l`. -/
def hashBuild (conj : Bool) : List UInt64 → UInt64
  | [] => hashFormula (unit conj)
  | [x] => x
  | x :: y :: xs => mixHash (if conj then 17 else 19) (mixHash x (hashBuild conj (y :: xs)))

/-- `hashBuild conj` of the hashes of `l` is the hash of `build conj l`. -/
theorem hashBuild_map (conj : Bool) :
    ∀ l : List Formula, hashBuild conj (l.map hashFormula) = hashFormula (build conj l)
  | [] => rfl
  | [_] => rfl
  | φ :: ψ :: l => by
    have ih := hashBuild_map conj (ψ :: l)
    simp only [List.map_cons] at ih ⊢
    rw [hashBuild, ih, build]
    cases conj <;> rfl

/-- `hashBuild conj (x :: l)` of a nonempty `l` mixes the connective's tag with the mix of `x`
and `hashBuild conj l`. -/
theorem hashBuild_cons (conj : Bool) (x : UInt64) :
    ∀ {l : List UInt64}, l ≠ [] →
      hashBuild conj (x :: l) = mixHash (if conj then 17 else 19) (mixHash x (hashBuild conj l))
  | _ :: _, _ => rfl

/-- `hashBuild conj (xs.reverse ++ [h])`, folding from the right end of the list
(`hashBuildRev_eq`). -/
def hashBuildRev (conj : Bool) (h : UInt64) : List UInt64 → UInt64
  | [] => h
  | x :: xs => hashBuildRev conj (mixHash (if conj then 17 else 19) (mixHash x h)) xs

/-- Replacing the last two hashes `x, h` by their combined hash does not change `hashBuild`. -/
theorem hashBuild_last (conj : Bool) (x h : UInt64) : ∀ ys : List UInt64,
    hashBuild conj (ys ++ [mixHash (if conj then 17 else 19) (mixHash x h)]) =
      hashBuild conj (ys ++ [x, h])
  | [] => rfl
  | y :: ys => by
    simp only [List.cons_append]
    rw [hashBuild_cons conj y (by simp), hashBuild_cons conj y (by simp),
      hashBuild_last conj x h ys]

/-- `hashBuildRev conj h xs` is `hashBuild conj (xs.reverse ++ [h])`. -/
theorem hashBuildRev_eq (conj : Bool) :
    ∀ (xs : List UInt64) (h : UInt64), hashBuildRev conj h xs = hashBuild conj (xs.reverse ++ [h])
  | [], _ => rfl
  | x :: xs, h => by
    rw [hashBuildRev, hashBuildRev_eq conj xs, hashBuild_last]
    simp

/-- `hashBuild`, recursing natively over the first `k` hashes and folding the rest from the
right end (`hashBuildCut_eq`). -/
def hashBuildCut (conj : Bool) : Nat → List UInt64 → UInt64
  | _, [] => hashFormula (unit conj)
  | _, [x] => x
  | 0, x :: y :: xs =>
    match (x :: y :: xs).reverse with
    | [] => hashFormula (unit conj)
    | h :: rest => hashBuildRev conj h rest
  | k + 1, x :: y :: xs =>
    mixHash (if conj then 17 else 19) (mixHash x (hashBuildCut conj k (y :: xs)))

/-- For every depth `k`, `hashBuildCut conj k` gives the same structural hash of the
right-associated chain with the listed child hashes as `hashBuild conj`. -/
theorem hashBuildCut_eq (conj : Bool) :
    ∀ (k : Nat) (l : List UInt64), hashBuildCut conj k l = hashBuild conj l
  | _, [] | _, [_] => by simp only [hashBuildCut, hashBuild]
  | 0, x :: y :: xs => by
    rw [hashBuildCut]
    split
    · rename_i h; simp at h
    · rename_i h rest hr
      rw [hashBuildRev_eq, ← List.reverse_cons, ← hr, List.reverse_reverse]
  | k + 1, x :: y :: xs => by rw [hashBuildCut, hashBuildCut_eq conj k, hashBuild]

/-- `hashBuild` at bounded native stack (`hashBuild_eq_hashBuildImpl`). -/
@[inline] def hashBuildImpl (conj : Bool) (l : List UInt64) : UInt64 := hashBuildCut conj 64 l

/-- `hashBuild` and its bounded-stack version `hashBuildImpl` give the same structural hash of
the right-associated chain with the listed child hashes. -/
@[csimp] theorem hashBuild_eq_hashBuildImpl : @hashBuild = @hashBuildImpl := by
  funext conj l; exact (hashBuildCut_eq conj 64 l).symm

/-- The compiled collect state of a chain (`St.col`): the literal table, the other
children with their hashes, and whether some literal's condition is `zsign conj`. -/
structure St where
  /-- The literal table: each atom polynomial with the combined condition on it. -/
  lits : KeySeq ListPoly SignSet
  /-- The keyed sequence of other children. Under `Inv`, each key carries its formula's hash and
  node count, and the sequence excludes `unit conj`. -/
  oth : KeySeq Key Unit
  /-- The flag that, under `Inv`, holds exactly when some literal has condition `zsign conj`. -/
  dead : Bool

namespace St

/-- No children. -/
def empty : St := ⟨.empty, .empty, false⟩

/-- The collect state as lists. -/
def col (s : St) : Col := ⟨s.lits.toList, s.oth.toList.map (KeySeq.mapKey Key.f)⟩

/-- `Col.step` on the compiled state, adding a child with its hash. -/
def stepKey (conj : Bool) (s : St) (k : Key) : St :=
  match k.f with
  | .atom p c =>
    let r := s.lits.push (comb conj) p (SignSet.ofCmp c)
    ⟨r.1, s.oth, s.dead || r.2 == zsign conj⟩
  | φ => if φ = unit conj then s else ⟨s.lits, (s.oth.push (fun a _ => a) k ()).1, s.dead⟩

/-- `Col.step` on the compiled state. -/
def step (conj : Bool) (s : St) (φ : Formula) : St := s.stepKey conj (key φ)

/-- The children of `a` followed by those of `b`. -/
def merge (conj : Bool) (a b : St) : St :=
  let r := KeySeq.merge (comb conj) (· == zsign conj) a.lits b.lits a.dead b.dead
  ⟨r.1, (KeySeq.merge (fun x _ => x) (fun _ => false) a.oth b.oth false false).1, r.2⟩

/-- Whether the combined chain is `zero conj`. -/
def absorbed (conj : Bool) (s : St) : Bool := s.dead || s.oth.contains (key (zero conj))

/-- The combined chain. -/
def out (conj : Bool) (s : St) : Formula := s.col.out conj

/-- The hashes of the children of the combined chain. -/
def hashes (s : St) : List UInt64 :=
  s.lits.toList.map hashLit ++ s.oth.toList.map (·.1.h)

/-- The node counts of the children of the combined chain. -/
def counts (s : St) : List Nat :=
  s.lits.toList.map (fun _ => 1) ++ s.oth.toList.map (·.1.n)

/-- The combined chain with its hash and its node count. -/
def outKey (conj : Bool) (s : St) : Key :=
  let ls := s.lits.toList
  let os := s.oth.toList
  ⟨hashBuild conj (ls.map hashLit ++ os.map (·.1.h)),
    join conj (ls.map (fun e => e.2.atom e.1) ++ os.map (·.1.f)),
    countBuild (ls.map (fun _ => 1) ++ os.map (·.1.n))⟩

/-- The invariant of a collect state of the connective `conj`. -/
structure Inv (conj : Bool) (s : St) : Prop where
  /-- The literal table is well formed. -/
  lits : s.lits.WF
  /-- The table of other children is well formed. -/
  oth : s.oth.WF
  /-- `dead` records whether some literal's condition is `zsign conj`. -/
  dead : s.dead = KeySeq.anyVal (· == zsign conj) s.lits.toList
  /-- No literal's condition is `usign conj`. -/
  sign : ∀ e ∈ s.lits.toList, e.2 ≠ usign conj
  /-- Each entry stores the structural hash and node count of its formula, and that formula is
  not `unit conj`, an atom or a node of `conj`. -/
  item : ∀ e ∈ s.oth.toList,
    e.1 = key e.1.f ∧ e.1.f ≠ unit conj ∧ isAtom e.1.f = false ∧ isNode conj e.1.f = false

/-- A state whose combined chain is a node of the connective. -/
def Good (conj : Bool) (s : St) : Prop :=
  s.Inv conj ∧ s.absorbed conj = false ∧ 2 ≤ s.lits.size + s.oth.size

end St

/-- A simplified formula with its hash, or a chain still in its collect state. -/
inductive Res where
  | done (k : Key)
  | pend (conj : Bool) (s : St)

/-- The simplified formula. -/
def Res.toF : Res → Formula
  | .done k => k.f
  | .pend conj s => s.out conj

/-- The invariant of a result. -/
def Res.Good : Res → Prop
  | .done k => isAtom k.f = false → k = key k.f
  | .pend conj s => s.Good conj

/-- Whether a result is `unit conj`. -/
def Res.isUnit (conj : Bool) : Res → Bool
  | .done k => decide (k.f = unit conj)
  | .pend .. => false

/-- The only child of a chain that is not `unit conj`, when it is a chain of the other
connective. -/
def solo (conj : Bool) : List Res → Option Res
  | [] => none
  | .done k :: rs => if k.f = unit conj then solo conj rs else none
  | .pend c x :: rs => if c ≠ conj ∧ rs.all (Res.isUnit conj) then some (.pend c x) else none

/-- Add a simplified child to the collect state of a chain. -/
def absorb (conj : Bool) (s : St) : Res → St
  | .pend c x => if c = conj then s.merge conj x else s.stepKey conj (x.outKey c)
  | .done k =>
    if isNode conj k.f then (parts conj k.f []).foldl (St.step conj) s else s.stepKey conj k

/-- The result of a chain from its collect state. -/
def finish (conj : Bool) (s : St) : Res :=
  if s.absorbed conj then .done (key (zero conj))
  else if s.lits.size + s.oth.size ≤ 1 then .done (s.outKey conj)
  else .pend conj s

/-- `combine` of the simplified children of a chain. -/
def chainImpl (conj : Bool) (rs : List Res) : Res :=
  match solo conj rs with
  | some r => r
  | none => finish conj (rs.foldl (absorb conj) St.empty)

/-- A compiled copy of `go`, for formulas of at most `small` nodes: compiled code calling
`go` itself would run `goC` (`go_eq_goC`). -/
def goShort : Nat → Bool → Formula → Formula
  | 0, pos, φ => if pos then φ else mkNot φ
  | _ + 1, pos, .atom p c => literal p (if pos then SignSet.ofCmp c else (SignSet.ofCmp c).compl)
  | _ + 1, pos, .tt => if pos then .tt else .ff
  | _ + 1, pos, .ff => if pos then .ff else .tt
  | fuel + 1, pos, .not p => goShort fuel (!pos) p
  | fuel + 1, pos, .and p q =>
    let cs := chain pos pos (.and p q) []
    bif cs.any (fun c => isIff c.2) then expandChain pos (cs.map fun c => goShort fuel c.1 c.2)
    else combine pos (cs.foldr (fun c acc => parts pos (goShort fuel c.1 c.2) acc) [])
  | fuel + 1, pos, .or p q =>
    let cs := chain (!pos) pos (.or p q) []
    bif cs.any (fun c => isIff c.2) then expandChain (!pos) (cs.map fun c => goShort fuel c.1 c.2)
    else combine (!pos) (cs.foldr (fun c acc => parts (!pos) (goShort fuel c.1 c.2) acc) [])
  | fuel + 1, pos, .iff p q => joinIff (goShort fuel) pos p q

/-- For every fuel and polarity, `goShort` and `go` agree. At zero fuel both return `φ` in
positive polarity and `mkNot φ` in negative polarity. With fuel remaining, both simplify the
selected polarity, combine repeated sign conditions and remove duplicate children in each chain,
and handle a biconditional at the current node through `joinIff`. A chain with an original
biconditional child goes through `expandChain`, which can retain the unexpanded combination. -/
theorem goShort_eq : ∀ (fuel : Nat) (pos : Bool) (φ : Formula), goShort fuel pos φ = go fuel pos φ
  | 0, _, _ | _ + 1, _, .atom _ _ | _ + 1, _, .tt | _ + 1, _, .ff => rfl
  | fuel + 1, pos, .not p => by rw [goShort, go]; exact goShort_eq fuel (!pos) p
  | fuel + 1, pos, .iff p q => by
    rw [goShort, go]
    have : goShort fuel = go fuel := funext fun c => funext fun φ => goShort_eq fuel c φ
    rw [this]
  | fuel + 1, pos, .and p q | fuel + 1, pos, .or p q => by
    rw [goShort, go]
    have : goShort fuel = go fuel := funext fun c => funext fun φ => goShort_eq fuel c φ
    simp only [this]

/-- The number of nodes up to which `goC` runs `goShort`, whose chains are collected as
lists, cheaper than collect states at that size. -/
def small : Nat := 64

/-- The budget `n` less the nodes of `φ`, or `none` if `φ` has more than `n`, after visiting
at most `n` of them. -/
def fits : Nat → Formula → Option Nat
  | 0, _ => none
  | n + 1, .atom _ _ | n + 1, .tt | n + 1, .ff => some n
  | n + 1, .not p => fits n p
  | n + 1, .and p q | n + 1, .or p q | n + 1, .iff p q =>
    match fits n p with
    | some m => fits m q
    | none => none

/-- The key of a result's formula (`Res.keyOf_eq`): an atom's is computed, a chain's comes
from the hashes of its children. -/
def Res.keyOf : Res → Key
  | .done k => if isAtom k.f then key k.f else k
  | .pend conj s => s.outKey conj

/-- `pick` on a result, which it keeps unless `pick` chooses an expansion. -/
def pickRes (r : Res) : Res :=
  if expandable r.toF then
    let w := pick r.toF
    if Formula.eqv w r.toF then r else .done (key w)
  else r

/-- `iffClose` on results. A biconditional of two results is hashed and counted from their
keys. -/
def iffCloseRes (a b : Res) : Res :=
  match b.toF with
  | .tt => a
  | .ff => .done (key (neg a.toF))
  | _ =>
    let ka := a.keyOf
    let kb := b.keyOf
    pickRes (.done ⟨mixHash 23 (mixHash ka.h kb.h), .iff a.toF b.toF, 1 + ka.n + kb.n⟩)

/-- Whether a result is a constant, without building a collect state's chain (a chain in
its collect state has at least two children, so it is never a constant). -/
def Res.isConst : Res → Bool
  | .done k => Simplify.isConst k.f
  | .pend .. => false

/-- `iffOpen` on results. -/
def iffOpenRes (f : Bool → Formula → Res) (pos : Bool) (q : Formula) (a : Res) : Res :=
  if a.isConst then f (constPos pos a.toF) q else iffCloseRes a (f pos q)

/-- `joinIff` on results. -/
def joinIffRes (f : Bool → Formula → Res) (pos : Bool) (p q : Formula) : Res :=
  if isConst p then f (constPos pos p) q
  else if isConst q then f (constPos pos q) p
  else iffOpenRes f pos q (f true p)

/-- `isNode conj` of a result, without building a collect state's chain. -/
def Res.isNodeOf (conj : Bool) : Res → Bool
  | .done k => isNode conj k.f
  | .pend c _ => c == conj

/-- `expandable` of a result: a collect state's chain is not a biconditional. -/
def Res.expandable : Res → Bool
  | .done k => Simplify.expandable k.f
  | .pend .. => false

/-- `expand dnf` of a result. -/
def Res.expand (dnf : Bool) : Res → Res
  | .done k =>
    if Simplify.expandable k.f then .done (key (Simplify.expand dnf k.f)) else .done k
  | r => r

/-- The node count of a result's formula, without building a collect state's chain. -/
def Res.count : Res → Nat
  | .done k => if isAtom k.f then Formula.nodeCount k.f else k.n
  | .pend _ s => countBuild s.counts

/-- `smaller` of two results, compared by their node counts. -/
def Res.smaller (a b : Res) : Res := if b.count ≤ a.count then b else a

/-- The chain of the connective `conj` from its simplified children `rs`, `iff` telling
whether a child was a biconditional: `expandChain` on the collect states of the chain and of
its two expansions, compared by the node counts of their keys. -/
def chainArm (conj iff : Bool) (rs : List Res) : Res :=
  if iff && !rs.any (Res.isNodeOf conj) && rs.any Res.expandable then
    (chainImpl conj rs).smaller (chainImpl conj (rs.map (Res.expand false))) |>.smaller
      (chainImpl conj (rs.map (Res.expand true)))
  else chainImpl conj rs

/-- `go`, returning chains that may still grow as collect states. -/
def goImpl : Nat → Bool → Formula → Res
  | 0, pos, φ => .done (key (if pos then φ else mkNot φ))
  | _ + 1, pos, .atom p c =>
    .done (leafKey (literal p (if pos then SignSet.ofCmp c else (SignSet.ofCmp c).compl)))
  | _ + 1, pos, .tt => .done (key (if pos then .tt else .ff))
  | _ + 1, pos, .ff => .done (key (if pos then .ff else .tt))
  | fuel + 1, pos, .not p => goImpl fuel (!pos) p
  | fuel + 1, pos, .and p q =>
    if (fits small (.and p q)).isSome then .done (key (goShort (fuel + 1) pos (.and p q))) else
    let cs := chain pos pos (.and p q) []
    chainArm pos (cs.any fun c => isIff c.2) (cs.map fun c => goImpl fuel c.1 c.2)
  | fuel + 1, pos, .or p q =>
    if (fits small (.or p q)).isSome then .done (key (goShort (fuel + 1) pos (.or p q))) else
    let cs := chain (!pos) pos (.or p q) []
    chainArm (!pos) (cs.any fun c => isIff c.2) (cs.map fun c => goImpl fuel c.1 c.2)
  | fuel + 1, pos, .iff p q => joinIffRes (goImpl fuel) pos p q

/-- Pending work of `goImplGo`: a formula to simplify with its fuel and polarity; the `n`
simplified children on top of the result list to combine as a chain; or the remaining steps
of a biconditional, after its left operand (`iffL`, the right operand `q` still to visit)
and after both (`iffR`, the left result `a`). -/
inductive Frame where
  | visit (fuel : Nat) (pos : Bool) (φ : Formula)
  | close (conj iff : Bool) (n : Nat)
  | iffL (fuel : Nat) (pos : Bool) (q : Formula)
  | iffR (a : Res)

/-- A bound on the steps `goImplGo` takes for one pending item. -/
noncomputable def Frame.cost : Frame → Nat
  | .visit _ _ φ => 3 * sizeOf φ
  | .iffL _ _ q => 3 * sizeOf q + 2
  | .close _ _ _ | .iffR _ => 1

/-- The frames visiting the children `cs` of a chain with fuel `fuel`. -/
def visits (fuel : Nat) (cs : List (Bool × Formula)) : List Frame :=
  cs.map fun c => .visit fuel c.1 c.2

/-- The total cost of the frames `visits fuel cs` is three times the total size of the
formulas of `cs`. -/
theorem visits_cost (fuel : Nat) (cs : List (Bool × Formula)) :
    ((visits fuel cs).map Frame.cost).sum = 3 * (cs.map fun c => sizeOf c.2).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [visits, List.map_cons, List.sum_cons, Frame.cost] at ih ⊢; omega

/-- The formulas of the chain of a conjunction have total size less than the conjunction. -/
theorem chain_and_lt (pos : Bool) (p q : Formula) :
    ((chain pos pos (.and p q) []).map fun c => sizeOf c.2).sum < sizeOf (Kernel.Body.and p q) := by
  have h₁ := chain_size pos pos q []
  have h₂ := chain_size pos pos p (chain pos pos q [])
  rw [chain]; split
  · simp only [List.map_nil, List.sum_nil, Kernel.Body.and.sizeOf_spec] at h₁ h₂ ⊢; omega
  · rename_i h; simp at h

/-- The formulas of the chain of a disjunction have total size less than the disjunction. -/
theorem chain_or_lt (pos : Bool) (p q : Formula) :
    ((chain (!pos) pos (.or p q) []).map fun c => sizeOf c.2).sum < sizeOf (Kernel.Body.or p q) := by
  have h₁ := chain_size (!pos) pos q []
  have h₂ := chain_size (!pos) pos p (chain (!pos) pos q [])
  rw [chain]; split
  · simp only [List.map_nil, List.sum_nil, Kernel.Body.or.sizeOf_spec] at h₁ h₂ ⊢; omega
  · rename_i h; cases pos <;> simp at h

/-- The first `n` entries of `xs`, reversed onto `acc`, and the rest of `xs` (`popN_eq`).
Moving the entries keeps a uniquely held collect state unshared, so `chainImpl` updates it
in place. -/
def popN {α : Type} : Nat → List α → List α → List α × List α
  | n + 1, x :: xs, acc => popN n xs (x :: acc)
  | _, xs, acc => (acc, xs)

/-- `popN n xs acc` is the first `n` entries of `xs` reversed onto `acc`, with `xs.drop n`. -/
theorem popN_eq {α : Type} : ∀ (n : Nat) (xs acc : List α),
    popN n xs acc = ((xs.take n).reverse ++ acc, xs.drop n)
  | 0, _, _ => by simp [popN]
  | _ + 1, [], _ => by simp [popN]
  | n + 1, x :: xs, acc => by rw [popN, popN_eq n xs]; simp

/-- `goImpl` over the pending work `todo` onto the results `rs`, at constant native stack
(`goImplGo_visit`). -/
def goImplGo : List Frame → List Res → Res
  | [], [] => .done (key .tt)
  | [], r :: _ => r
  | .visit 0 pos φ :: todo, rs => goImplGo todo (.done (key (if pos then φ else mkNot φ)) :: rs)
  | .visit (_ + 1) pos (.atom p c) :: todo, rs =>
    goImplGo todo
      (.done (leafKey (literal p (if pos then SignSet.ofCmp c else (SignSet.ofCmp c).compl))) :: rs)
  | .visit (_ + 1) pos .tt :: todo, rs => goImplGo todo (.done (key (if pos then .tt else .ff)) :: rs)
  | .visit (_ + 1) pos .ff :: todo, rs => goImplGo todo (.done (key (if pos then .ff else .tt)) :: rs)
  | .visit (fuel + 1) pos (.not p) :: todo, rs => goImplGo (.visit fuel (!pos) p :: todo) rs
  | .visit (fuel + 1) pos (.and p q) :: todo, rs =>
    if (fits small (.and p q)).isSome then
      goImplGo todo (.done (key (goShort (fuel + 1) pos (.and p q))) :: rs)
    else
      let cs := chain pos pos (.and p q) []
      have := chain_and_lt pos p q
      goImplGo (visits fuel cs ++ .close pos (cs.any fun c => isIff c.2) cs.length :: todo) rs
  | .visit (fuel + 1) pos (.or p q) :: todo, rs =>
    if (fits small (.or p q)).isSome then
      goImplGo todo (.done (key (goShort (fuel + 1) pos (.or p q))) :: rs)
    else
      let cs := chain (!pos) pos (.or p q) []
      have := chain_or_lt pos p q
      goImplGo (visits fuel cs ++ .close (!pos) (cs.any fun c => isIff c.2) cs.length :: todo) rs
  | .visit (fuel + 1) pos (.iff p q) :: todo, rs =>
    if isConst p then goImplGo (.visit fuel (constPos pos p) q :: todo) rs
    else if isConst q then goImplGo (.visit fuel (constPos pos q) p :: todo) rs
    else goImplGo (.visit fuel true p :: .iffL fuel pos q :: todo) rs
  | .iffL fuel pos q :: todo, a :: rs =>
    if a.isConst then goImplGo (.visit fuel (constPos pos a.toF) q :: todo) rs
    else goImplGo (.visit fuel pos q :: .iffR a :: todo) rs
  | .iffL _ _ _ :: todo, [] => goImplGo todo []
  | .iffR a :: todo, b :: rs => goImplGo todo (iffCloseRes a b :: rs)
  | .iffR _ :: todo, [] => goImplGo todo []
  | .close conj iff n :: todo, rs =>
    let (cs, rs) := popN n rs []
    goImplGo todo (chainArm conj iff cs :: rs)
termination_by todo => (todo.map Frame.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals try simp only [visits_cost, Frame.cost, Kernel.Body.not.sizeOf_spec,
    Kernel.Body.iff.sizeOf_spec] at *
  all_goals first | omega | exact Nat.mul_pos (by decide) (Formula.sizeOf_pos _)

/-- Running `goImplGo` with a `visit` frame on top pushes the `goImpl` result of that formula
and continues with the remaining frames. -/
theorem goImplGo_visit : ∀ (fuel : Nat) (pos : Bool) (φ : Formula) (todo : List Frame)
    (rs : List Res), goImplGo (.visit fuel pos φ :: todo) rs = goImplGo todo (goImpl fuel pos φ :: rs)
  | 0, _, _, _, _ => by rw [goImplGo, goImpl]
  | _ + 1, _, .atom _ _, _, _ | _ + 1, _, .tt, _, _ | _ + 1, _, .ff, _, _ => by
    rw [goImplGo, goImpl]
  | fuel + 1, pos, .not p, todo, rs => by rw [goImplGo, goImplGo_visit fuel, goImpl]
  | fuel + 1, pos, .iff p q, todo, rs => by
    rw [goImplGo, goImpl]
    unfold joinIffRes
    by_cases hp : isConst p
    · simp only [hp, ↓reduceIte]; rw [goImplGo_visit fuel]
    by_cases hq : isConst q
    · simp only [hp, hq, ↓reduceIte, Bool.false_eq_true]; rw [goImplGo_visit fuel]
    simp only [hp, hq, ↓reduceIte, Bool.false_eq_true]
    rw [goImplGo_visit fuel, goImplGo]
    unfold iffOpenRes
    by_cases ha : (goImpl fuel true p).isConst
    · simp only [ha, ↓reduceIte]; rw [goImplGo_visit fuel]
    · simp only [ha, ↓reduceIte, Bool.false_eq_true]; rw [goImplGo_visit fuel, goImplGo]
  | fuel + 1, pos, .and p q, todo, rs => by
    rw [goImplGo, goImpl]; split
    · rfl
    · rw [visits_go fuel (goImplGo_visit fuel), goImplGo]
      simp only [popN_eq, List.append_nil]
      congr 2
      · rw [List.take_left' (by simp), List.reverse_reverse]
      · rw [List.drop_left' (by simp)]
  | fuel + 1, pos, .or p q, todo, rs => by
    rw [goImplGo, goImpl]; split
    · rfl
    · rw [visits_go fuel (goImplGo_visit fuel), goImplGo]
      simp only [popN_eq, List.append_nil]
      congr 2
      · rw [List.take_left' (by simp), List.reverse_reverse]
      · rw [List.drop_left' (by simp)]
where
  visits_go (fuel : Nat)
      (ih : ∀ (pos : Bool) (φ : Formula) (todo : List Frame) (rs : List Res),
        goImplGo (.visit fuel pos φ :: todo) rs = goImplGo todo (goImpl fuel pos φ :: rs)) :
      ∀ (cs : List (Bool × Formula)) (todo : List Frame) (rs : List Res),
        goImplGo (visits fuel cs ++ todo) rs =
          goImplGo todo ((cs.map fun c => goImpl fuel c.1 c.2).reverse ++ rs)
    | [], _, _ => rfl
    | c :: cs, todo, rs => by
      simp only [visits, List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc]
      rw [ih]; exact visits_go fuel ih cs todo _

/-- `goImpl`, recursing natively with at most `k` calls pending, tail calls not counted, and
handing the formulas beyond that to `goImplGo` (`goImplCut_eq`). -/
def goImplCut : Nat → Nat → Bool → @& Formula → Res
  | 0, fuel, pos, φ => goImplGo [.visit fuel pos φ] []
  | _ + 1, 0, pos, φ => .done (key (if pos then φ else mkNot φ))
  | _ + 1, _ + 1, pos, .atom p c =>
    .done (leafKey (literal p (if pos then SignSet.ofCmp c else (SignSet.ofCmp c).compl)))
  | _ + 1, _ + 1, pos, .tt => .done (key (if pos then .tt else .ff))
  | _ + 1, _ + 1, pos, .ff => .done (key (if pos then .ff else .tt))
  | k + 1, fuel + 1, pos, .not p => goImplCut (k + 1) fuel (!pos) p
  | k + 1, fuel + 1, pos, .and p q =>
    if (fits small (.and p q)).isSome then .done (key (goShort (fuel + 1) pos (.and p q))) else
    let cs := chain pos pos (.and p q) []
    chainArm pos (cs.any fun c => isIff c.2) (cs.map fun c => goImplCut k fuel c.1 c.2)
  | k + 1, fuel + 1, pos, .or p q =>
    if (fits small (.or p q)).isSome then .done (key (goShort (fuel + 1) pos (.or p q))) else
    let cs := chain (!pos) pos (.or p q) []
    chainArm (!pos) (cs.any fun c => isIff c.2) (cs.map fun c => goImplCut k fuel c.1 c.2)
  | k + 1, fuel + 1, pos, .iff p q => joinIffRes (goImplCut k fuel) pos p q

/-- `goImplCut k` allows at most `k` pending recursive calls to `goImplCut` and hands a subproblem
to `goImplGo` when its cutoff reaches zero. For every fuel and polarity, `goImplCut k` and
`goImpl` return the same simplification of `φ`, or of its negation for `pos = false`: the same
`.done` key with its stored hash, formula and node count, or the same `.pend` connective and
collect state. -/
theorem goImplCut_eq : ∀ (k fuel : Nat) (pos : Bool) (φ : Formula),
    goImplCut k fuel pos φ = goImpl fuel pos φ
  | 0, fuel, pos, φ => by rw [goImplCut, goImplGo_visit, goImplGo]
  | _ + 1, 0, _, _ | _ + 1, _ + 1, _, .atom _ _ | _ + 1, _ + 1, _, .tt
  | _ + 1, _ + 1, _, .ff => by rw [goImplCut, goImpl]
  | k + 1, fuel + 1, pos, .not p => by rw [goImplCut, goImpl, goImplCut_eq (k + 1) fuel]
  | k + 1, fuel + 1, pos, .iff p q | k + 1, fuel + 1, pos, .and p q
  | k + 1, fuel + 1, pos, .or p q => by
    rw [goImplCut, goImpl]
    have : goImplCut k fuel = goImpl fuel := funext fun c => funext fun φ => goImplCut_eq k fuel c φ
    simp only [this]

/-- `goImpl` at bounded native stack (`goImpl_eq_goImplRun`). -/
@[inline] def goImplRun (fuel : Nat) (pos : Bool) (φ : Formula) : Res := goImplCut 64 fuel pos φ

/-- For every fuel and polarity, `goImpl` and its bounded-stack version `goImplRun` return the
same simplification of `φ`, or of its negation for `pos = false`: the same `.done` key with its
stored hash, formula and node count, or the same `.pend` connective and collect state. -/
@[csimp] theorem goImpl_eq_goImplRun : @goImpl = @goImplRun := by
  funext fuel pos φ; exact (goImplCut_eq 64 fuel pos φ).symm

/-- `go` by `goShort` on a formula of at most `small` nodes, otherwise by `goImpl`
(`go_eq_goC`). -/
def goC (fuel : Nat) (pos : Bool) (φ : Formula) : Formula :=
  if (fits small φ).isSome then goShort fuel pos φ else (goImpl fuel pos φ).toF

/-- `St.step` of a child that is not an atom leaves the state unchanged if the child is
`unit conj`, and otherwise pushes its key into the other children. -/
theorem St.step_other (conj : Bool) (s : St) {φ : Formula} (h : isAtom φ = false) :
    s.step conj φ =
      if φ = unit conj then s else ⟨s.lits, (s.oth.push (fun a _ => a) (key φ) ()).1, s.dead⟩ := by
  cases φ <;> first | rfl | (simp [isAtom] at h)

/-- Adding `k` with `St.stepKey` agrees with adding `k.f` with `St.step` if `k.f` is an atom or
`k = key k.f`. -/
theorem St.stepKey_eq (conj : Bool) (s : St) {k : Key} (hk : isAtom k.f = false → k = key k.f) :
    s.stepKey conj k = s.step conj k.f := by
  cases ha : isAtom k.f
  · rw [St.step, ← hk ha]
  · obtain ⟨h, f⟩ := k
    cases f <;> first | rfl | (simp [isAtom] at ha)

/-- Replacing each formula of `L` by its `key` and then by the key's formula gives back `L`. -/
theorem unkey (L : List (Formula × Unit)) :
    (L.map (KeySeq.mapKey key)).map (KeySeq.mapKey Key.f) = L := by
  induction L with
  | nil => rfl
  | cons e L ih => rw [List.map_cons, List.map_cons, ih]; rfl

/-- Under the invariant, the other children of a state are the keys of the other children of
its list form `s.col`. -/
theorem St.oth_eq {s : St} (hs : s.Inv conj) : s.oth.toList = s.col.oth.map (KeySeq.mapKey key) := by
  show s.oth.toList = (s.oth.toList.map (KeySeq.mapKey Key.f)).map (KeySeq.mapKey key)
  rw [List.map_map]
  conv => lhs; rw [← List.map_id s.oth.toList]
  apply List.map_congr_left
  intro e he
  show e = (key e.1.f, e.2)
  rw [← (hs.item e he).1]

/-- Under the invariant, no other child of `s.col` is `unit conj`, an atom, or a node of the
connective. -/
theorem St.item_col {s : St} (hs : s.Inv conj) :
    ∀ e ∈ s.col.oth, e.1 ≠ unit conj ∧ isAtom e.1 = false ∧ isNode conj e.1 = false := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact (hs.item e' he').2

/-- Under the invariant, the other children of `s.col` are distinct. -/
theorem St.distinct_oth {s : St} (hs : s.Inv conj) : KeySeq.Distinct s.col.oth :=
  KeySeq.distinct_of_map (g := key) (by rw [← St.oth_eq hs]; exact KeySeq.distinct_toList hs.oth)

/-- Under the invariant, `s.hashes` are the hashes of the children of `s.col`. -/
theorem St.hashes_eq {s : St} (hs : s.Inv conj) : s.hashes = s.col.items.map hashFormula := by
  simp only [St.hashes, St.col, Col.items, List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun e _ => hashLit_eq e
  apply List.map_congr_left
  intro e he
  exact congrArg Key.h (hs.item e he).1

/-- The literal of an entry of the literal table has one node. -/
theorem nodeCount_lit (e : ListPoly × SignSet) : Formula.nodeCount (e.2.atom e.1) = 1 := by
  obtain ⟨p, ⟨_ | _, _ | _, _ | _⟩⟩ := e <;> rfl

/-- Under the invariant, `s.counts` are the node counts of the children of `s.col`. -/
theorem St.counts_eq {s : St} (hs : s.Inv conj) :
    s.counts = s.col.items.map Formula.nodeCount := by
  simp only [St.counts, St.col, Col.items, List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun e _ => (nodeCount_lit e).symm
  apply List.map_congr_left
  intro e he
  exact congrArg Key.n (hs.item e he).1

/-- The formula of `s.outKey conj` is the combined chain `s.out conj`. -/
theorem St.outKey_f (conj : Bool) (s : St) : (s.outKey conj).f = s.out conj := by
  simp only [St.outKey, St.out, St.col, Col.out, Col.items, List.map_map]
  rfl

/-- Under the invariant, when the combined chain is `build conj` of the children,
`s.outKey conj` is the `key` of its formula. -/
theorem St.outKey_good {s : St} (hs : s.Inv conj) (hb : s.out conj = build conj s.col.items) :
    s.outKey conj = key (s.outKey conj).f := by
  rw [St.outKey_f]
  show (⟨hashBuild conj s.hashes, (s.outKey conj).f, countBuild s.counts⟩ : Key) = _
  rw [St.outKey_f, St.hashes_eq hs, hashBuild_map, St.counts_eq hs, countBuild_map conj, hb]
  rfl

/-- On a list of at most one formula, `join conj` is `build conj`. -/
theorem join_short (conj : Bool) : ∀ l : List Formula, l.length ≤ 1 → join conj l = build conj l
  | [], _ => by cases conj <;> rfl
  | [_], _ => rfl
  | _ :: _ :: _, h => by simp at h

/-- The empty state satisfies the invariant. -/
theorem St.inv_empty (conj : Bool) : St.empty.Inv conj where
  lits := KeySeq.wf_empty
  oth := KeySeq.wf_empty
  dead := by simp only [St.empty, KeySeq.toList_empty]; rfl
  sign := by simp [St.empty, KeySeq.toList_empty]
  item := by simp [St.empty, KeySeq.toList_empty]

/-- The list form of the empty state has no children. -/
theorem St.col_empty : St.empty.col = ⟨[], []⟩ := by
  simp only [St.col, St.empty, KeySeq.toList_empty, List.map_nil]

/-- Starting from a state satisfying `Inv`, adding a child that is not a node of the selected
connective by `St.step` preserves `Inv` and agrees with `Col.step` on the list form. -/
theorem St.step_spec (conj : Bool) {s : St} (hs : s.Inv conj) {ψ : Formula}
    (hn : isNode conj ψ = false) :
    (s.step conj ψ).Inv conj ∧ (s.step conj ψ).col = s.col.step conj ψ := by
  cases ha : isAtom ψ
  · rw [St.step_other conj s ha, Col.step_other conj s.col ha]
    by_cases hu : ψ = unit conj
    · rw [ite_eq_left hu, ite_eq_left hu]; exact ⟨hs, rfl⟩
    · rw [ite_eq_right hu, ite_eq_right hu]
      obtain ⟨w, ht, -⟩ := KeySeq.push_spec (fun a _ => a) hs.oth (key ψ) ()
      refine ⟨⟨hs.lits, w, hs.dead, hs.sign, ?_⟩, ?_⟩
      · show ∀ e ∈ (s.oth.push (fun a _ => a) (key ψ) ()).1.toList, _
        rw [ht]
        exact KeySeq.forall_pushL _ (fun e => e.1 = key e.1.f ∧ e.1.f ≠ unit conj ∧
          isAtom e.1.f = false ∧ isNode conj e.1.f = false) (fun _ _ _ h _ => h) hs.item
          (key ψ) () ⟨rfl, hu, ha, hn⟩
      · show (⟨s.lits.toList, (s.oth.push (fun a _ => a) (key ψ) ()).1.toList.map
          (KeySeq.mapKey Key.f)⟩ : Col) = _
        rw [ht, St.oth_eq hs, KeySeq.pushL_map key_inj, unkey]; rfl
  · obtain ⟨p, k, rfl⟩ : ∃ p k, ψ = .atom p k := by
      cases ψ <;> first | exact ⟨_, _, rfl⟩ | (simp [isAtom] at ha)
    obtain ⟨w, ht, hv⟩ := KeySeq.push_spec (comb conj) hs.lits p (SignSet.ofCmp k)
    refine ⟨⟨w, hs.oth, ?_, ?_, hs.item⟩, ?_⟩
    · show (s.dead || (s.lits.push (comb conj) p (SignSet.ofCmp k)).2 == zsign conj) =
        KeySeq.anyVal _ (s.lits.push (comb conj) p (SignSet.ofCmp k)).1.toList
      rw [ht, KeySeq.anyVal_pushL _ _ (fun a b h => by
          rw [beq_iff_eq] at h ⊢; rw [h, comb_zsign]) (KeySeq.distinct_toList hs.lits),
        ← hs.dead, hv]
    · show ∀ e ∈ (s.lits.push (comb conj) p (SignSet.ofCmp k)).1.toList, _
      rw [ht]
      exact KeySeq.forall_pushL _ (fun e => e.2 ≠ usign conj)
        (fun _ _ b h _ => comb_ne_usign conj b h) hs.sign p _ (ofCmp_ne_usign conj k)
    · show (⟨(s.lits.push (comb conj) p (SignSet.ofCmp k)).1.toList,
        s.oth.toList.map (KeySeq.mapKey Key.f)⟩ : Col) = _
      rw [ht]; rfl

/-- Starting from a state satisfying `Inv`, adding a list of children that are not nodes of the
selected connective by `St.step` preserves `Inv` and agrees with the fold of `Col.step` on the
list form. -/
theorem St.steps_spec (conj : Bool) :
    ∀ (l : List Formula) {s : St}, s.Inv conj → (∀ ψ ∈ l, isNode conj ψ = false) →
      (l.foldl (St.step conj) s).Inv conj ∧
        (l.foldl (St.step conj) s).col = l.foldl (Col.step conj) s.col
  | [], _, hs, _ => ⟨hs, rfl⟩
  | ψ :: l, s, hs, hl => by
    obtain ⟨w, hc⟩ := St.step_spec conj hs (hl ψ (.head _))
    obtain ⟨w', hc'⟩ := St.steps_spec conj l w fun x hx => hl x (.tail _ hx)
    refine ⟨w', ?_⟩
    rw [List.foldl_cons, hc', hc, List.foldl_cons]

/-- No value satisfies the predicate that is constantly `false`. -/
theorem anyVal_false {κ β : Type} (l : List (κ × β)) :
    KeySeq.anyVal (fun _ => false) l = false := by
  simp [KeySeq.anyVal]

/-- `St.merge` of two states with the invariant has the invariant, and its list form merges the
literal entries, combining by `comb conj`, and the other children. -/
theorem St.merge_spec (conj : Bool) {a b : St} (ha : a.Inv conj) (hb : b.Inv conj) :
    (a.merge conj b).Inv conj ∧ (a.merge conj b).col =
      ⟨KeySeq.mergeL (comb conj) a.col.lits b.col.lits,
        KeySeq.mergeL (fun x _ => x) a.col.oth b.col.oth⟩ := by
  have habs : ∀ x y : SignSet, (x == zsign conj) = true → (comb conj x y == zsign conj) = true :=
    fun x y h => by rw [beq_iff_eq] at h ⊢; rw [h, comb_zsign]
  have habs' : ∀ x y : SignSet, (x == zsign conj) = true → (comb conj y x == zsign conj) = true :=
    fun x y h => by rw [beq_iff_eq] at h ⊢; rw [h, comb_zsign']
  obtain ⟨w₁, t₁, v₁⟩ := KeySeq.merge_spec (comb conj) (· == zsign conj) habs habs' ha.lits
    hb.lits ha.dead hb.dead
  obtain ⟨w₂, t₂, -⟩ := KeySeq.merge_spec (fun x _ => x) (fun _ : Unit => false)
    (fun _ _ h => h) (fun _ _ h => h) ha.oth hb.oth (anyVal_false _).symm (anyVal_false _).symm
  refine ⟨⟨w₁, w₂, v₁, ?_, ?_⟩, ?_⟩
  · show ∀ e ∈ (KeySeq.merge (comb conj) (· == zsign conj) a.lits b.lits a.dead b.dead).1.toList, _
    rw [t₁]
    exact KeySeq.forall_mergeL _ (fun e => e.2 ≠ usign conj)
      (fun _ _ y h _ => comb_ne_usign conj y h) (KeySeq.distinct_toList hb.lits) ha.sign hb.sign
  · show ∀ e ∈ (KeySeq.merge (fun x _ => x) (fun _ => false) a.oth b.oth false false).1.toList, _
    rw [t₂]
    exact KeySeq.forall_mergeL _ (fun e => e.1 = key e.1.f ∧ e.1.f ≠ unit conj ∧
      isAtom e.1.f = false ∧ isNode conj e.1.f = false) (fun _ _ _ h _ => h)
      (KeySeq.distinct_toList hb.oth) ha.item hb.item
  · show (⟨(KeySeq.merge (comb conj) (· == zsign conj) a.lits b.lits a.dead b.dead).1.toList,
      (KeySeq.merge (fun x _ => x) (fun _ => false) a.oth b.oth false false).1.toList.map
        (KeySeq.mapKey Key.f)⟩ : Col) = _
    rw [t₁, t₂, St.oth_eq ha, St.oth_eq hb, KeySeq.mergeL_map key_inj, unkey]; rfl

/-- No literal condition of a `Good` state is `zsign conj` or `usign conj`. -/
theorem St.good_lits (conj : Bool) {s : St} (hs : s.Good conj) :
    ∀ e ∈ s.lits.toList, e.2 ≠ zsign conj ∧ e.2 ≠ usign conj := by
  intro e he
  refine ⟨fun h => ?_, hs.1.sign e he⟩
  have hd : s.dead = false := by
    have := hs.2.1; simp only [St.absorbed, Bool.or_eq_false_iff] at this; exact this.1
  rw [hs.1.dead, KeySeq.anyVal, List.any_eq_false] at hd
  exact hd e he (by rw [h]; exact beq_self_eq_true _)

/-- Under the invariant, if the other children do not contain `key φ`, then no other child of
`s.col` is `φ`. -/
theorem St.mem_oth (s : St) (hs : s.Inv conj) {φ : Formula}
    (h : s.oth.contains (key φ) = false) : ∀ e ∈ s.col.oth, e.1 ≠ φ := by
  intro e he hφ
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  have hk : e'.1 = key φ := by rw [(hs.item e' he').1]; exact congrArg key hφ
  have := (KeySeq.contains_iff hs.oth (key φ)).mpr ⟨e'.2, by rw [← hk]; exact he'⟩
  rw [this] at h
  exact nomatch h

/-- No child of the combined chain of a `Good` state is a constant or a node of the
connective. -/
theorem St.items_good (conj : Bool) {s : St} (hs : s.Good conj) :
    ∀ φ ∈ s.col.items, isConst φ = false ∧ isNode conj φ = false := by
  intro φ hφ
  rcases List.mem_append.mp hφ with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨h₁, h₂⟩ := St.good_lits conj hs e he
    obtain ⟨k, hk, -⟩ := atom_of conj h₁ h₂ e.1
    rw [hk]; exact ⟨rfl, by cases conj <;> rfl⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨hu, -, hn⟩ := St.item_col hs.1 e he
    have hz : e.1 ≠ zero conj := by
      have := hs.2.1; simp only [St.absorbed, Bool.or_eq_false_iff] at this
      exact St.mem_oth s hs.1 this.2 e he
    refine ⟨?_, hn⟩
    cases hc : isConst e.1
    · rfl
    · rcases isConst_eq conj hc with h | h
      · exact absurd h hu
      · exact absurd h hz

/-- The list of formulas supplied to `join` has one entry per literal-table entry and one per
other-child entry. -/
theorem St.length_items (s : St) : s.col.items.length = s.lits.size + s.oth.size := by
  simp [St.col, Col.items, KeySeq.size_eq]

/-- The combined chain of a `Good` state is `build conj` of its children. -/
theorem St.out_good (conj : Bool) {s : St} (hs : s.Good conj) :
    s.out conj = build conj s.col.items :=
  join_build conj _ fun φ h => (St.items_good conj hs φ h).1

/-- Flattening the combined chain of a good state gives the state's list of children followed
by `acc`. -/
theorem St.parts_out (conj : Bool) {s : St} (hs : s.Good conj) (acc : List Formula) :
    parts conj (s.out conj) acc = s.col.items ++ acc := by
  rw [St.out_good conj hs]
  refine parts_build conj _ (fun h => ?_) (fun φ h => (St.items_good conj hs φ h).2) acc
  have h1 := St.length_items s
  rw [h, List.length_nil] at h1
  have := hs.2.2
  omega

/-- The combined chain of a `Good` state of the connective `c ≠ conj` is not a node of `conj`,
not an atom, and not `unit conj`. -/
theorem St.out_opp {c conj : Bool} (h : c ≠ conj) {s : St} (hs : s.Good c) :
    isNode conj (s.out c) = false ∧ isAtom (s.out c) = false ∧ s.out c ≠ unit conj := by
  obtain ⟨a, b, hab⟩ := build_node c (l := s.col.items) (by rw [St.length_items]; exact hs.2.2)
  rw [St.out_good c hs, hab]
  exact isNode_node h a b

/-- Adding the literals of entries whose conditions are neither `zsign conj` nor `usign conj`
by `Col.step` pushes the entries into the literal entries, combining by `comb conj`. -/
theorem foldl_step_lits (conj : Bool) :
    ∀ (L : List (ListPoly × SignSet)), (∀ e ∈ L, e.2 ≠ zsign conj ∧ e.2 ≠ usign conj) →
      ∀ c : Col, (L.map fun e => e.2.atom e.1).foldl (Col.step conj) c =
        ⟨L.foldl (fun l e => KeySeq.pushL (comb conj) l e.1 e.2) c.lits, c.oth⟩
  | [], _, _ => rfl
  | e :: L, h, c => by
    obtain ⟨k, hk, hs⟩ := atom_of conj (h e (.head _)).1 (h e (.head _)).2 e.1
    rw [List.map_cons, List.foldl_cons, hk, Col.step_atom, hs,
      foldl_step_lits conj L (fun x hx => h x (.tail _ hx))]
    rfl

/-- Adding children that are neither `unit conj` nor atoms by `Col.step` pushes them into the
other children. -/
theorem foldl_step_oth (conj : Bool) :
    ∀ (L : List (Formula × Unit)), (∀ e ∈ L, e.1 ≠ unit conj ∧ isAtom e.1 = false) →
      ∀ c : Col, (L.map (·.1)).foldl (Col.step conj) c =
        ⟨c.lits, L.foldl (fun l e => KeySeq.pushL (fun a _ => a) l e.1 e.2) c.oth⟩
  | [], _, _ => rfl
  | e :: L, h, c => by
    rw [List.map_cons, List.foldl_cons, Col.step_other conj c (h e (.head _)).2,
      ite_eq_right (h e (.head _)).1, foldl_step_oth conj L (fun x hx => h x (.tail _ hx))]
    rfl

/-- Adding the children of the combined chain of a `Good` state to `c` by `Col.step` merges
the state's literal entries and other children into those of `c`. -/
theorem St.fold_items (conj : Bool) {s : St} (hs : s.Good conj) (c : Col) :
    s.col.items.foldl (Col.step conj) c =
      ⟨KeySeq.mergeL (comb conj) c.lits s.col.lits, KeySeq.mergeL (fun x _ => x) c.oth s.col.oth⟩ := by
  rw [Col.items, List.foldl_append, foldl_step_lits conj s.col.lits (St.good_lits conj hs),
    foldl_step_oth conj s.col.oth
      (fun e he => ⟨(St.item_col hs.1 e he).1, (St.item_col hs.1 e he).2.1⟩)]
  simp only
  rw [KeySeq.foldl_pushL _ _ s.col.lits (KeySeq.distinct_toList hs.1.lits),
    KeySeq.foldl_pushL _ _ s.col.oth (St.distinct_oth hs.1)]

/-- Starting from a state satisfying `Inv`, adding a `Good` result with `absorb` preserves `Inv`
and agrees with adding to the list form by `Col.step`, in order, the parts of the result's formula
obtained by flattening its outermost occurrences of the connective selected by `conj` from left to
right, taking a formula with any other root constructor as one part. -/
theorem absorb_spec (conj : Bool) {s : St} (hs : s.Inv conj) {r : Res} (hr : r.Good) :
    (absorb conj s r).Inv conj ∧
      (absorb conj s r).col = (parts conj r.toF []).foldl (Col.step conj) s.col := by
  have hparts : ∀ φ, ∀ ψ ∈ parts conj φ [], isNode conj ψ = false := fun φ ψ h =>
    (isNode_parts conj φ [] ψ h).resolve_left (by simp)
  cases r with
  | done k =>
    simp only [absorb, Res.toF]
    split
    · exact St.steps_spec conj _ hs (hparts k.f)
    · rename_i hn
      have hn : isNode conj k.f = false := by simpa using hn
      rw [St.stepKey_eq conj s hr, parts_leaf conj hn]
      exact St.step_spec conj hs hn
  | pend c x =>
    by_cases hc : c = conj
    · subst hc
      simp only [absorb, ite_true]
      obtain ⟨w, hcol⟩ := St.merge_spec c hs hr.1
      refine ⟨w, ?_⟩
      rw [hcol, Res.toF, St.parts_out c hr, List.append_nil, St.fold_items c hr]
    · simp only [absorb, hc, ite_false]
      obtain ⟨hn, -, -⟩ := St.out_opp hc hr
      rw [St.stepKey_eq conj s (fun _ => St.outKey_good hr.1 (St.out_good c hr)), St.outKey_f, Res.toF,
        parts_leaf conj hn]
      exact St.step_spec conj hs hn

/-- The children of a chain from its simplified children. -/
def chainParts (conj : Bool) (rs : List Res) : List Formula :=
  rs.foldr (fun r acc => parts conj r.toF acc) []

/-- Adding `chainParts conj rs` by `Col.step` is adding the parts of each result in turn. -/
theorem foldl_chainParts (conj : Bool) :
    ∀ (rs : List Res) (c : Col), (chainParts conj rs).foldl (Col.step conj) c =
      rs.foldl (fun c r => (parts conj r.toF []).foldl (Col.step conj) c) c
  | [], _ => rfl
  | r :: rs, c => by
    rw [chainParts, List.foldr_cons, parts_acc, List.foldl_append, List.foldl_cons]
    exact foldl_chainParts conj rs _

/-- Starting from a state `s` satisfying `Inv`, absorbing `Good` results in order with `absorb`
preserves `Inv`. The list form of the resulting state is obtained from `s.col` by adding with
`Col.step conj`, for each result in turn, the parts of its formula: flatten its outermost
occurrences of the connective selected by `conj` from left to right, and take each subformula whose
root has a different constructor as one part. -/
theorem foldl_absorb (conj : Bool) :
    ∀ (rs : List Res) {s : St}, s.Inv conj → (∀ r ∈ rs, r.Good) →
      (rs.foldl (absorb conj) s).Inv conj ∧ (rs.foldl (absorb conj) s).col =
        rs.foldl (fun c r => (parts conj r.toF []).foldl (Col.step conj) c) s.col
  | [], _, hs, _ => ⟨hs, rfl⟩
  | r :: rs, s, hs, h => by
    obtain ⟨w, hc⟩ := absorb_spec conj hs (h r (.head _))
    obtain ⟨w', hc'⟩ := foldl_absorb conj rs w fun x hx => h x (.tail _ hx)
    refine ⟨w', ?_⟩
    rw [List.foldl_cons, hc', hc, List.foldl_cons]

/-- `finish` of a state with the invariant is a `Good` result whose formula is the combined
chain of the state. -/
theorem finish_spec (conj : Bool) {s : St} (hs : s.Inv conj) :
    (finish conj s).Good ∧ (finish conj s).toF = s.col.out conj := by
  unfold finish
  split
  · rename_i ha
    refine ⟨fun _ => rfl, (join_zero conj _ ?_).symm⟩
    simp only [St.absorbed, Bool.or_eq_true] at ha
    rcases ha with ha | ha
    · rw [hs.dead, KeySeq.anyVal, List.any_eq_true] at ha
      obtain ⟨e, he, hz⟩ := ha
      rw [beq_iff_eq] at hz
      refine List.mem_append_left _ (List.mem_map.mpr ⟨e, he, ?_⟩)
      rw [hz, atom_zsign]
    · obtain ⟨b, hb⟩ := (KeySeq.contains_iff hs.oth _).mp ha
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(zero conj, b),
        List.mem_map.mpr ⟨_, hb, rfl⟩, rfl⟩)
  · split
    · rename_i hle
      refine ⟨fun _ => St.outKey_good hs ?_, St.outKey_f conj s⟩
      exact join_short conj _ (by rw [St.length_items]; omega)
    · rename_i ha hle
      exact ⟨⟨hs, by simpa using ha, by omega⟩, rfl⟩

/-- Adding the parts of results that are all `unit conj` by `Col.step` changes nothing. -/
theorem foldl_units (conj : Bool) :
    ∀ (rs : List Res), rs.all (Res.isUnit conj) = true → ∀ c : Col,
      (chainParts conj rs).foldl (Col.step conj) c = c
  | [], _, _ => rfl
  | .done k :: rs, h, c => by
    simp only [List.all_cons, Bool.and_eq_true, Res.isUnit, decide_eq_true_eq] at h
    obtain ⟨hk, h⟩ := h
    have hu : isNode conj (unit conj) = false := by cases conj <;> rfl
    have ha : isAtom (unit conj) = false := by cases conj <;> rfl
    rw [chainParts, List.foldr_cons, Res.toF, hk, parts_leaf conj hu, List.foldl_cons,
      Col.step_other conj c ha, ite_eq_left rfl]
    exact foldl_units conj rs h c
  | .pend _ _ :: _, h, _ => by simp [Res.isUnit] at h

/-- When `solo` finds a result `r` among `Good` results, `r` is `Good`, its formula is neither
an atom nor `unit conj`, and adding the chain's parts by `Col.step` is adding `r`'s formula. -/
theorem solo_spec (conj : Bool) :
    ∀ (rs : List Res) {r : Res}, solo conj rs = some r → (∀ x ∈ rs, x.Good) →
      r.Good ∧ ∀ c : Col, (chainParts conj rs).foldl (Col.step conj) c = c.step conj r.toF ∧
        isAtom r.toF = false ∧ r.toF ≠ unit conj
  | [], _, h, _ => nomatch h
  | .done k :: rs, r, h, hg => by
    simp only [solo] at h
    split at h
    · rename_i hu
      obtain ⟨g, hf⟩ := solo_spec conj rs h fun x hx => hg x (.tail _ hx)
      refine ⟨g, fun c => ⟨?_, (hf c).2⟩⟩
      have hn : isNode conj (unit conj) = false := by cases conj <;> rfl
      have ha : isAtom (unit conj) = false := by cases conj <;> rfl
      rw [chainParts, List.foldr_cons, Res.toF, hu, parts_leaf conj hn, List.foldl_cons,
        Col.step_other conj c ha, ite_eq_left rfl]
      exact (hf c).1
    · exact nomatch h
  | .pend c' x :: rs, r, h, hg => by
    simp only [solo] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      have hx : x.Good c' := hg _ (.head _)
      obtain ⟨hn, ha, hu⟩ := St.out_opp hc.1 hx
      refine ⟨hx, fun c => ⟨?_, ha, hu⟩⟩
      rw [chainParts, List.foldr_cons, Res.toF, parts_leaf conj hn, List.foldl_cons]
      exact foldl_units conj rs hc.2 _
    · exact nomatch h

/-- For `Good` inputs, `chainImpl` returns a `Good` result whose formula is `combine conj` of the
concatenated `conj`-parts of their formulas. The `conj`-parts of a formula are obtained by
flattening its outermost occurrences of the connective selected by `conj` from left to right,
taking a formula with any other root constructor as one part. -/
theorem chainImpl_spec (conj : Bool) (rs : List Res) (h : ∀ r ∈ rs, r.Good) :
    (chainImpl conj rs).Good ∧ (chainImpl conj rs).toF = combine conj (chainParts conj rs) := by
  rw [combine_eq_out]
  unfold chainImpl
  split
  · rename_i r hr
    obtain ⟨g, hf⟩ := solo_spec conj rs hr h
    refine ⟨g, ?_⟩
    obtain ⟨he, ha, hu⟩ := hf ⟨[], []⟩
    rw [he, Col.step_other conj _ ha, ite_eq_right hu]
    rfl
  · obtain ⟨w, hc⟩ := foldl_absorb conj rs (St.inv_empty conj) h
    obtain ⟨g, ht⟩ := finish_spec conj w
    refine ⟨g, ?_⟩
    rw [ht, hc, St.col_empty, foldl_chainParts]

/-- The key of a `Good` result is `key` of its formula: the formula with its structural hash and
node count. -/
theorem Res.keyOf_eq {r : Res} (h : r.Good) : r.keyOf = key r.toF := by
  cases r with
  | done k =>
    simp only [Res.keyOf, Res.toF]
    split
    · rfl
    · rename_i ha; exact h (by simpa using ha)
  | pend conj s =>
    simp only [Res.keyOf, Res.toF]
    rw [St.outKey_good h.1 (St.out_good conj h), St.outKey_f]

/-- `pickRes` of a `Good` result is a `Good` result whose formula is `pick` of its formula: for an
`expandable` biconditional, the one with fewest nodes among it and its conjunctive and disjunctive
expansions, the later on a tie; any other formula unchanged. -/
theorem pickRes_spec {r : Res} (hr : r.Good) : (pickRes r).Good ∧ (pickRes r).toF = pick r.toF := by
  unfold pickRes
  split
  · simp only
    split
    · rename_i h; exact ⟨hr, (Formula.eqv_iff.mp h).symm⟩
    · exact ⟨fun _ => rfl, rfl⟩
  · rename_i h
    refine ⟨hr, ?_⟩
    cases hf : r.toF <;> simp_all [expandable, pick]

/-- For `Good` results `a` and `b`, `iffCloseRes a b` is a `Good` result whose formula is `iffClose`
of their formulas: `a`'s formula when `b`'s is `.tt`, its negation by `neg` when `b`'s is `.ff`, and
otherwise the smallest of their biconditional and, when that is `expandable`, its conjunctive and
disjunctive expansions, the later on a tie. -/
theorem iffCloseRes_spec {a b : Res} (ha : a.Good) (hb : b.Good) :
    (iffCloseRes a b).Good ∧ (iffCloseRes a b).toF = iffClose a.toF b.toF := by
  have hk : (⟨mixHash 23 (mixHash a.keyOf.h b.keyOf.h), .iff a.toF b.toF,
      1 + a.keyOf.n + b.keyOf.n⟩ : Key) = key (.iff a.toF b.toF) := by
    rw [Res.keyOf_eq ha, Res.keyOf_eq hb]; rfl
  have hp := pickRes_spec (r := .done ⟨mixHash 23 (mixHash a.keyOf.h b.keyOf.h), .iff a.toF b.toF,
    1 + a.keyOf.n + b.keyOf.n⟩) (fun _ => hk)
  unfold iffCloseRes iffClose
  cases hf : b.toF <;> rw [hf] at hp
  case tt => exact ⟨ha, rfl⟩
  case ff => exact ⟨fun _ => rfl, rfl⟩
  all_goals exact hp

/-- The combined chain of a `Good` state is a node of the connective. -/
theorem Res.out_node {c : Bool} {s : St} (h : s.Good c) : ∃ a b, s.out c = node c a b := by
  obtain ⟨a, b, hab⟩ := build_node c (l := s.col.items) (by rw [St.length_items]; exact h.2.2)
  exact ⟨a, b, by rw [St.out_good c h, hab]⟩

/-- For a `Good` result, `Res.isConst` is `isConst` of its formula: whether that formula is `.tt` or
`.ff`. -/
theorem Res.isConst_eq {r : Res} (h : r.Good) : r.isConst = Simplify.isConst r.toF := by
  cases r with
  | done k => rfl
  | pend c s =>
    obtain ⟨a, b, hab⟩ := Res.out_node (c := c) h
    simp only [Res.isConst, Res.toF, hab]
    cases c <;> rfl

/-- If `f` produces `Good` results with formulas `g`, then for a `Good` result `a`,
`iffOpenRes f pos q a` is a `Good` result whose formula is `iffOpen g pos q` of `a`'s formula:
`g pos q` when that formula is `.tt`, `g (!pos) q` when it is `.ff`, and otherwise `iffClose` of
it and `g pos q`. -/
theorem iffOpenRes_spec (f : Bool → Formula → Res) (g : Bool → Formula → Formula)
    (hf : ∀ c φ, (f c φ).Good ∧ (f c φ).toF = g c φ) (pos : Bool) (q : Formula) {a : Res}
    (ha : a.Good) :
    (iffOpenRes f pos q a).Good ∧ (iffOpenRes f pos q a).toF = iffOpen g pos q a.toF := by
  have hc := iffCloseRes_spec ha (hf pos q).1
  rw [(hf pos q).2] at hc
  unfold iffOpenRes iffOpen
  rw [Res.isConst_eq ha]
  by_cases h : Simplify.isConst a.toF
  · simp only [h, ↓reduceIte]; exact hf _ _
  · simp only [h, ↓reduceIte, Bool.false_eq_true]; exact hc

/-- If `f` produces `Good` results with formulas `g`, then `joinIffRes f pos p q` is a `Good` result
whose formula is `joinIff g pos p q`: when `p` is `.tt` or `.ff`, `q` simplified by `g` at `pos` or
`!pos` respectively; likewise with `p` and `q` exchanged when only `q` is a constant; and otherwise
the case split of `iffOpen` on the left operand simplified at positive polarity, `g true p`. -/
theorem joinIffRes_spec (f : Bool → Formula → Res) (g : Bool → Formula → Formula)
    (hf : ∀ c φ, (f c φ).Good ∧ (f c φ).toF = g c φ) (pos : Bool) (p q : Formula) :
    (joinIffRes f pos p q).Good ∧ (joinIffRes f pos p q).toF = joinIff g pos p q := by
  have ho := iffOpenRes_spec f g hf pos q (hf true p).1
  rw [(hf true p).2] at ho
  unfold joinIffRes joinIff
  split
  · exact hf _ _
  split
  · exact hf _ _
  · exact ho

/-- `expandChain conj rs` is `combine conj` of the parts of `rs` when some child is a node of the
connective or none is `expandable`. -/
theorem expandChain_eq (conj : Bool) {rs : List Formula}
    (h : (!rs.any (isNode conj) && rs.any expandable) = false) :
    expandChain conj rs = combine conj (rs.foldr (parts conj) []) := by
  rw [expandChain, h, Bool.cond_false]

/-- For a `Good` result, `Res.isNodeOf conj` is `isNode conj` of its formula: whether that formula's
root is the connective selected by `conj`. -/
theorem Res.isNodeOf_eq (conj : Bool) {r : Res} (h : r.Good) :
    r.isNodeOf conj = isNode conj r.toF := by
  cases r with
  | done k => rfl
  | pend c s =>
    obtain ⟨a, b, hab⟩ := Res.out_node (c := c) h
    simp only [Res.isNodeOf, Res.toF, hab]
    cases c <;> cases conj <;> rfl

/-- For a `Good` result, `Res.expandable` is `expandable` of its formula: whether that formula is a
biconditional of two biconditional-free operands sharing an atom polynomial. -/
theorem Res.expandable_eq {r : Res} (h : r.Good) : r.expandable = Simplify.expandable r.toF := by
  cases r with
  | done k => rfl
  | pend c s =>
    obtain ⟨a, b, hab⟩ := Res.out_node (c := c) h
    simp only [Res.expandable, Res.toF, hab]
    cases c <;> rfl

/-- `expand dnf` leaves a formula that is not `expandable` unchanged. -/
theorem expand_of_not {dnf : Bool} {φ : Formula} (h : expandable φ = false) :
    expand dnf φ = φ := by
  cases φ <;> simp_all [expand]

/-- `Res.expand dnf` of a `Good` result is a `Good` result whose formula is `expand dnf` of its
formula: an `expandable` biconditional becomes its disjunctive expansion for `dnf = true` and its
conjunctive expansion otherwise, and any other formula is unchanged. -/
theorem Res.expand_spec (dnf : Bool) {r : Res} (h : r.Good) :
    (r.expand dnf).Good ∧ (r.expand dnf).toF = Simplify.expand dnf r.toF := by
  cases r with
  | done k =>
    simp only [Res.expand]
    split
    · exact ⟨fun _ => rfl, rfl⟩
    · rename_i he
      exact ⟨h, (expand_of_not (φ := k.f) (by simpa using he)).symm⟩
  | pend c s =>
    obtain ⟨a, b, hab⟩ := Res.out_node (c := c) h
    refine ⟨h, ?_⟩
    simp only [Res.expand, Res.toF, hab]
    cases c <;> rfl

/-- `Res.smaller` of `Good` results is a `Good` result whose formula is `smaller` of their formulas:
the one with fewer syntax nodes, the second on a tie. -/
theorem Res.smaller_spec {a b : Res} (ha : a.Good) (hb : b.Good) :
    (a.smaller b).Good ∧ (a.smaller b).toF = Simplify.smaller a.toF b.toF := by
  have hn : ∀ r : Res, r.Good → r.count = Formula.nodeCount r.toF := by
    intro r h
    have hc : r.count = r.keyOf.n := by
      cases r with
      | done k => simp only [Res.keyOf, Res.count]; split <;> rfl
      | pend c s => rfl
    rw [hc, Res.keyOf_eq h]; rfl
  unfold Res.smaller Simplify.smaller
  rw [hn a ha, hn b hb]
  split
  · exact ⟨hb, rfl⟩
  · exact ⟨ha, rfl⟩

/-- `l.any p = l.any q` when `p` and `q` agree on the elements of `l`. -/
theorem any_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.any_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

/-- For `Good` inputs, expanding the results by `Res.expand dnf` and taking their `conj`-parts
gives the concatenated `conj`-parts of the formulas after `expand dnf`. The `conj`-parts of a
formula are obtained by flattening its outermost occurrences of the connective selected by `conj`
from left to right, taking a formula with any other root constructor as one part. -/
theorem chainParts_expand (conj dnf : Bool) :
    ∀ rs : List Res, (∀ r ∈ rs, r.Good) →
      chainParts conj (rs.map (Res.expand dnf)) =
        (rs.map Res.toF).foldr (fun r acc => parts conj (expand dnf r) acc) []
  | [], _ => rfl
  | r :: rs, h => by
    have ih := chainParts_expand conj dnf rs fun r' hr' => h r' (by simp [hr'])
    simp only [chainParts, List.map_cons, List.foldr_cons] at ih ⊢
    rw [(Res.expand_spec dnf (h r (by simp))).2]
    exact congrArg _ ih

/-- For `Good` inputs, `chainArm` returns a `Good` result whose formula is `expandChain conj` of
their formulas when `iff` holds, and otherwise `combine conj` of the concatenated `conj`-parts of
their formulas. The `conj`-parts of a formula are obtained by flattening its outermost occurrences
of the connective selected by `conj` from left to right, taking a formula with any other root
constructor as one part. -/
theorem chainArm_spec (conj iff : Bool) (rs : List Res) (h : ∀ r ∈ rs, r.Good) :
    (chainArm conj iff rs).Good ∧ (chainArm conj iff rs).toF =
      (bif iff then expandChain conj (rs.map Res.toF)
      else combine conj ((rs.map Res.toF).foldr (parts conj) [])) := by
  have hc := chainImpl_spec conj rs h
  have hn : (chainImpl conj rs).toF = combine conj ((rs.map Res.toF).foldr (parts conj) []) := by
    rw [hc.2, chainParts, List.foldr_map]
  have hx : ∀ dnf, (chainImpl conj (rs.map (Res.expand dnf))).Good ∧
      (chainImpl conj (rs.map (Res.expand dnf))).toF =
        combine conj ((rs.map Res.toF).foldr (fun r acc => parts conj (expand dnf r) acc) []) := by
    intro dnf
    have hg : ∀ r ∈ rs.map (Res.expand dnf), r.Good := by
      intro r hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      exact (Res.expand_spec dnf (h r' hr')).1
    have := chainImpl_spec conj _ hg
    exact ⟨this.1, by rw [this.2, chainParts_expand conj dnf rs h]⟩
  have hnode : rs.any (Res.isNodeOf conj) = (rs.map Res.toF).any (isNode conj) := by
    rw [List.any_map]; exact any_congr_mem fun r hr => Res.isNodeOf_eq conj (h r hr)
  have hexp : rs.any Res.expandable = (rs.map Res.toF).any expandable := by
    rw [List.any_map]; exact any_congr_mem fun r hr => Res.expandable_eq (h r hr)
  unfold chainArm
  cases iff
  · exact ⟨hc.1, hn⟩
  · rw [Bool.cond_true, Bool.true_and, hnode, hexp]
    cases hb : (!(rs.map Res.toF).any (isNode conj) && (rs.map Res.toF).any expandable)
    · rw [expandChain_eq conj hb]
      exact ⟨hc.1, hn⟩
    · simp only [ite_true]
      have h01 := Res.smaller_spec hc.1 (hx false).1
      have h012 := Res.smaller_spec h01.1 (hx true).1
      refine ⟨h012.1, ?_⟩
      rw [h012.2, h01.2, hn, (hx false).2, (hx true).2, expandChain, hb, Bool.cond_true]

/-- `goImpl fuel pos φ` is a `Good` result whose formula is `go fuel pos φ`, the fuel-limited
simplification of `φ` for `pos = true` and of its negation for `pos = false`. At zero fuel that
formula is `φ` or `mkNot φ` respectively. -/
theorem goImpl_spec : ∀ (fuel : Nat) (pos : Bool) (φ : Formula),
    (goImpl fuel pos φ).Good ∧ (goImpl fuel pos φ).toF = go fuel pos φ
  | 0, _, _ => ⟨fun _ => rfl, rfl⟩
  | _ + 1, _, .atom _ _ => ⟨leafKey_good _, leafKey_f _⟩
  | _ + 1, _, .tt | _ + 1, _, .ff => ⟨fun _ => rfl, rfl⟩
  | fuel + 1, pos, .not p => by
    rw [goImpl, go]
    exact goImpl_spec fuel (!pos) p
  | fuel + 1, pos, .iff p q => by
    rw [goImpl, go]
    exact joinIffRes_spec _ _ (goImpl_spec fuel) pos p q
  | fuel + 1, pos, .and p q => by
    rw [goImpl]
    split
    · exact ⟨fun _ => rfl, goShort_eq _ _ _⟩
    rw [go]
    have hg : ∀ r ∈ (chain pos pos (.and p q) []).map (fun c => goImpl fuel c.1 c.2), Res.Good r :=
      fun r hr => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr
        exact (goImpl_spec fuel c.1 c.2).1
    refine ⟨(chainArm_spec pos _ _ hg).1, ?_⟩
    rw [(chainArm_spec pos _ _ hg).2, List.map_map]
    have : (Res.toF ∘ fun c : Bool × Formula => goImpl fuel c.1 c.2) = fun c => go fuel c.1 c.2 :=
      funext fun c => (goImpl_spec fuel c.1 c.2).2
    rw [this, List.foldr_map]
  | fuel + 1, pos, .or p q => by
    rw [goImpl]
    split
    · exact ⟨fun _ => rfl, goShort_eq _ _ _⟩
    rw [go]
    have hg : ∀ r ∈ (chain (!pos) pos (.or p q) []).map (fun c => goImpl fuel c.1 c.2), Res.Good r :=
      fun r hr => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr
        exact (goImpl_spec fuel c.1 c.2).1
    refine ⟨(chainArm_spec (!pos) _ _ hg).1, ?_⟩
    rw [(chainArm_spec (!pos) _ _ hg).2, List.map_map]
    have : (Res.toF ∘ fun c : Bool × Formula => goImpl fuel c.1 c.2) = fun c => go fuel c.1 c.2 :=
      funext fun c => (goImpl_spec fuel c.1 c.2).2
    rw [this, List.foldr_map]

/-- For every fuel and polarity, `go` and its compiled version `goC`, which runs `goShort` on
formulas of at most `small` nodes and `goImpl` otherwise, agree. At zero fuel both return `φ` in
positive polarity and `mkNot φ` in negative polarity. With fuel remaining, both simplify the
selected polarity, combine repeated sign conditions and remove duplicate children in each chain,
and handle a biconditional at the current node through `joinIff`. A chain with an original
biconditional child goes through `expandChain`, which can retain the unexpanded combination. -/
@[csimp] theorem go_eq_goC : @go = @goC := by
  funext fuel pos φ
  unfold goC
  split
  · exact (goShort_eq fuel pos φ).symm
  · exact (goImpl_spec fuel pos φ).2.symm

end Simplify

end Hex.VirtualSubst
