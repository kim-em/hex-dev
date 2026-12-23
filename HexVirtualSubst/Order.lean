/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Gauss

@[expose] public section

/-!
Elimination order within a block of like quantifiers.

Adjacent quantifiers of one kind commute, so the eliminator may eliminate any
coordinate of the innermost block first by exchanging it with the innermost
coordinate. Candidates are ranked: a coordinate with a Gauss pivot first, then
one of least degree, then the innermost source binder.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula

/-- The image of position `i` under the exchange of positions `j` and `k`. -/
def swapIndex (j k i : Nat) : Nat := if i = j then k else if i = k then j else i

/-- `l` with entries `j` and `k` exchanged, reading `d` past its end. -/
def swapList {α : Type} (d : α) (j k : Nat) (l : List α) : List α :=
  (l.set j (l.getD k d)).set k (l.getD j d)

/-- Exchange coordinates `j` and `k` in every term. -/
def ListPoly.swap (j k : Nat) (p : ListPoly) : ListPoly :=
  p.map fun t => (swapList 0 j k t.1, t.2)

namespace Formula

/-- Exchange coordinates `j` and `k` in every atom. -/
def swap (j k : Nat) : Formula → Formula
  | .atom p c => .atom (ListPoly.swap j k p) c
  | .tt => .tt
  | .ff => .ff
  | .not p => .not (swap j k p)
  | .and p q => .and (swap j k p) (swap j k q)
  | .or p q => .or (swap j k p) (swap j k q)
  | .iff p q => .iff (swap j k p) (swap j k q)

/-- `swap a b` is `Formula.rebuild` with each atom's polynomial exchanged by
`ListPoly.swap a b` and every connective kept. -/
theorem swap_eq_rebuild (a b : Nat) (φ : Formula) :
    swap a b φ =
      Formula.rebuild (fun p c => .atom (ListPoly.swap a b p) c) .tt .ff .not .and .or .iff φ := by
  induction φ <;> simp only [swap, Formula.rebuild, *]

/-- `swap`, recursing natively to depth `k` and rebuilding the subformulas below it with
`Formula.rebuildGo` (`swapCut_eq`). -/
def swapCut (a b : Nat) : Nat → @& Formula → Formula
  | 0, φ =>
    Formula.rebuildGo (fun p c => .atom (ListPoly.swap a b p) c) .tt .ff .not .and .or .iff .tt
      [.visit φ] []
  | _ + 1, .atom p c => .atom (ListPoly.swap a b p) c
  | _ + 1, .tt => .tt
  | _ + 1, .ff => .ff
  | k + 1, .not p => .not (swapCut a b k p)
  | k + 1, .and p q => .and (swapCut a b k p) (swapCut a b k q)
  | k + 1, .or p q => .or (swapCut a b k p) (swapCut a b k q)
  | k + 1, .iff p q => .iff (swapCut a b k p) (swapCut a b k q)

/-- At every cutoff depth `k`, `swapCut a b k` agrees with `swap a b`: both exchange coordinates
`a` and `b` in each atom polynomial and preserve the formula constructors. -/
theorem swapCut_eq (a b : Nat) : ∀ (k : Nat) (φ : Formula), swapCut a b k φ = swap a b φ
  | 0, φ => by rw [swapCut, Formula.rebuildGo_single, swap_eq_rebuild]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => by simp only [swapCut, swap]
  | k + 1, .not p => by simp only [swapCut, swap, swapCut_eq a b k p]
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => by
    simp only [swapCut, swap, swapCut_eq a b k p, swapCut_eq a b k q]

/-- `swap` at bounded native stack (`swap_eq_swapImpl`). -/
@[inline] def swapImpl (a b : Nat) (φ : Formula) : Formula := swapCut a b 64 φ

/-- `swap` and `swapImpl` agree: both exchange the two coordinates in each atom polynomial and
preserve the formula constructors. -/
@[csimp] theorem swap_eq_swapImpl : @swap = @swapImpl := by
  funext a b φ; exact (swapCut_eq a b 64 φ).symm

/-- Move coordinate `j` to `m` by an exchange, or leave `φ` when they agree. -/
def swapTo (j m : Nat) (φ : Formula) : Formula := if j = m then φ else swap j m φ

end Formula

namespace Order

/-- Whether coordinate `j`, moved to coordinate `m`, has a Gauss pivot among
the restricting equations `eqs` of the matrix (`Gauss.equations`). -/
def pivot (eqs : List ListPoly) (j m : Nat) : Bool :=
  eqs.any fun p => (Gauss.linear? m (MvPoly.Kernel.normalize (ListPoly.swap j m p))).isSome

/-- The order on ranks `(no pivot, degree, source binder)`: lexicographic,
the larger source binder (the more inner one) first. -/
def lt (a b : Nat × Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && b.2.2 < a.2.2)))

/-- Insert before the first entry of no lesser rank. -/
def insert (x : (Nat × Nat × Nat) × Nat) :
    List ((Nat × Nat × Nat) × Nat) → List ((Nat × Nat × Nat) × Nat)
  | [] => [x]
  | y :: ys => if lt y.1 x.1 then y :: insert x ys else x :: y :: ys

/-- The coordinates `n, …, n + b` of a block, for eliminating coordinate
`n + b` of a normalized matrix with restricting equations `eqs`, best first: a Gauss
pivot, then the least degree, then the innermost source binder, where `slots[i]` is the
source binder of coordinate `n + i`. The degree of coordinate `j` is `deg j`. -/
noncomputable def orderBy (n b : Nat) (slots : List Nat) (eqs : List ListPoly) (deg : Nat → Nat) :
    List Nat :=
  let m := n + b
  let rank j : Nat × Nat × Nat :=
    (if pivot eqs j m then 0 else 1, deg j, slots.getD (j - n) j)
  (((List.range (b + 1)).map (n + ·)).foldr (fun j acc => insert (rank j, j) acc) []).map (·.2)

/-- `insert x` is `insertLE` for the order "not of greater rank", `fun a b => !lt b.1 a.1`. -/
theorem insert_eq_insertLE (x : (Nat × Nat × Nat) × Nat) :
    ∀ ys, insert x ys = insertLE (fun a b => !lt b.1 a.1) x ys
  | [] => rfl
  | y :: ys => by
    by_cases h : lt y.1 x.1 = true
    · simp [insert, insertLE, h, insert_eq_insertLE x ys]
    · simp [insert, insertLE, h]

/-- The relation `fun a b => !lt b.1 a.1` ("not of greater rank") is transitive. -/
theorem lt_le_trans (a b c : (Nat × Nat × Nat) × Nat) :
    (!lt b.1 a.1) = true → (!lt c.1 b.1) = true → (!lt c.1 a.1) = true := by
  obtain ⟨⟨a₁, a₂, a₃⟩, _⟩ := a
  obtain ⟨⟨b₁, b₂, b₃⟩, _⟩ := b
  obtain ⟨⟨c₁, c₂, c₃⟩, _⟩ := c
  simp only [lt, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff,
    Bool.and_eq_false_imp, decide_eq_false_iff_not, beq_iff_eq]
  omega

/-- The relation `fun a b => !lt b.1 a.1` ("not of greater rank") is total. -/
theorem lt_le_total (a b : (Nat × Nat × Nat) × Nat) :
    ((!lt b.1 a.1) || (!lt a.1 b.1)) = true := by
  obtain ⟨⟨a₁, a₂, a₃⟩, _⟩ := a
  obtain ⟨⟨b₁, b₂, b₃⟩, _⟩ := b
  simp only [lt, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff,
    Bool.and_eq_false_imp, decide_eq_false_iff_not, beq_iff_eq]
  omega

/-- The ranked coordinates `n + i, …, n + i + k - 1` of `orderBy`, reading the source
binders from `ss` in one pass and, where `ss` has run out, the current coordinate `j`,
as `slots.getD` does. -/
def ranked (m n : Nat) (eqs : List ListPoly) (deg : Nat → Nat) :
    Nat → List Nat → Nat → List ((Nat × Nat × Nat) × Nat)
  | _, _, 0 => []
  | i, ss, k + 1 =>
    let j := n + i
    ((if pivot eqs j m then 0 else 1, deg j, ss.headD j), j) :: ranked m n eqs deg (i + 1) ss.tail k

/-- For each `t` with `i ≤ t < i + k`, in increasing order, `ranked m n eqs deg i ss k` lists
coordinate `n + t` with its rank, taking the source binder from `ss.getD (t - i) (n + t)`. -/
theorem ranked_eq (m n : Nat) (eqs : List ListPoly) (deg : Nat → Nat) :
    ∀ (k i : Nat) (ss : List Nat), ranked m n eqs deg i ss k =
      (List.range' i k).map fun t =>
        ((if pivot eqs (n + t) m then 0 else 1, deg (n + t), ss.getD (t - i) (n + t)), n + t)
  | 0, _, _ => rfl
  | k + 1, i, ss => by
    rw [ranked, ranked_eq m n eqs deg k (i + 1) ss.tail, List.range'_succ, List.map_cons]
    cases ss with
    | nil => simp
    | cons s ss =>
      refine List.cons_eq_cons.mpr ⟨by simp, List.map_congr_left fun t ht => ?_⟩
      have := (List.mem_range'_1.mp ht).1
      have e : t - i = (t - (i + 1)) + 1 := by omega
      simp [e]

/-- `ranked` after the reversed list `acc`, by tail calls (`rankedOnto_eq`). -/
def rankedOnto (m n : Nat) (eqs : List ListPoly) (deg : Nat → Nat) :
    Nat → List Nat → Nat → List ((Nat × Nat × Nat) × Nat) → List ((Nat × Nat × Nat) × Nat)
  | _, _, 0, acc => acc.reverse
  | i, ss, k + 1, acc =>
    let j := n + i
    rankedOnto m n eqs deg (i + 1) ss.tail k
      (((if pivot eqs j m then 0 else 1, deg j, ss.headD j), j) :: acc)

/-- `rankedOnto` with accumulator `acc` is `acc.reverse` followed by `ranked`. -/
theorem rankedOnto_eq (m n : Nat) (eqs : List ListPoly) (deg : Nat → Nat) :
    ∀ (k i : Nat) (ss : List Nat) (acc : List ((Nat × Nat × Nat) × Nat)),
      rankedOnto m n eqs deg i ss k acc = acc.reverse ++ ranked m n eqs deg i ss k
  | 0, _, _, _ => by simp [rankedOnto, ranked]
  | k + 1, i, ss, acc => by
    rw [rankedOnto, rankedOnto_eq m n eqs deg k, ranked]
    simp

/-- `ranked`, recursing natively over the first `d` coordinates and continuing with
`rankedOnto` (`rankedCut_eq`). -/
def rankedCut (m n : Nat) (eqs : List ListPoly) (deg : Nat → Nat) :
    Nat → Nat → List Nat → Nat → List ((Nat × Nat × Nat) × Nat)
  | 0, i, ss, k => rankedOnto m n eqs deg i ss k []
  | _ + 1, _, _, 0 => []
  | d + 1, i, ss, k + 1 =>
    let j := n + i
    ((if pivot eqs j m then 0 else 1, deg j, ss.headD j), j) :: rankedCut m n eqs deg d (i + 1) ss.tail k

/-- At every cutoff depth `d`, `rankedCut m n eqs deg d` agrees with `ranked m n eqs deg`: both
produce the same pivot-availability, degree, and source-binder rank for each coordinate. -/
theorem rankedCut_eq (m n : Nat) (eqs : List ListPoly) (deg : Nat → Nat) :
    ∀ (d i : Nat) (ss : List Nat) (k : Nat),
      rankedCut m n eqs deg d i ss k = ranked m n eqs deg i ss k
  | 0, i, ss, k => by rw [rankedCut, rankedOnto_eq]; simp
  | _ + 1, _, _, 0 => rfl
  | d + 1, i, ss, k + 1 => by rw [rankedCut, rankedCut_eq m n eqs deg d, ranked]

/-- `ranked` at native stack independent of the number of coordinates
(`ranked_eq_rankedImpl`). Each rank still runs `pivot`, whose walk of `eqs` is not
covered here. -/
@[inline] def rankedImpl (m n : Nat) (eqs : List ListPoly) (deg : Nat → Nat) (i : Nat)
    (ss : List Nat) (k : Nat) : List ((Nat × Nat × Nat) × Nat) :=
  rankedCut m n eqs deg 64 i ss k

/-- Both functions produce the same coordinate ranks, and `rankedImpl` bounds the native stack
used to traverse the coordinates. -/
@[csimp] theorem ranked_eq_rankedImpl : @ranked = @rankedImpl := by
  funext m n eqs deg i ss k
  exact (rankedCut_eq m n eqs deg 64 i ss k).symm

/-- `orderBy` with one pass over `slots` and the `O(b log b)` stable merge sort: the same
ranks and the same order as `orderBy`'s insertion sort (`orderBy_eq_orderByImpl`). -/
def orderByImpl (n b : Nat) (slots : List Nat) (eqs : List ListPoly)
    (deg : Nat → Nat) : List Nat :=
  ((ranked (n + b) n eqs deg 0 slots (b + 1)).mergeSort (fun a b => !lt b.1 a.1)).map (·.2)

/-- Both return the coordinates `n, …, n + b` in stable order by pivot availability, then degree,
then source binder, innermost first. -/
@[csimp] theorem orderBy_eq_orderByImpl : @orderBy = @orderByImpl := by
  funext n b slots eqs deg
  simp only [orderBy, orderByImpl, ranked_eq, List.range_eq_range', Nat.sub_zero]
  congr 1
  rw [← foldr_insertLE _ lt_le_trans lt_le_total]
  simp only [List.foldr_map, insert_eq_insertLE, Nat.add_sub_cancel_left]

end Order

end Hex.VirtualSubst
