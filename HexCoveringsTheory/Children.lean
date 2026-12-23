/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Level

/-!
# Children of a covering

A covering of coordinate `k` over the base `S = pathSet path k` lists boundary points, at which
its family has a root of a given index, and children: cells over root indices of subfamilies.
Over a delineation `D` of the whole family every boundary is a fixed stack root
(`IdxOK`), so checks made at boundary points over different points of the base combine:

* `contains_sound`: a chain cell assigned to a child lies in the child's cell;
* `checkSector_valid`: a child cell is valid for its subfamily at the child's point, so it is a
  stack cell of the subfamily.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings TauCeti Set

namespace HexCoveringsTheory

/-- The first `k` coordinates of a list as a point of `ℝᵏ`. A missing coordinate reads `0`, a
fallback that is unreachable by pipeline invariant: `PtOK` supplies `k ≤ y.length`, under
which `ofFn_bx` reduces the read to the prefix, `List.ofFn (bx k y) = y.take k`. -/
def bx (k : ℕ) (y : List ℝ) : Fin k → ℝ := fun i ↦ y.getD i 0

/-- For `k ≤ y.length`, the coordinate list of `bx k y` is the prefix of length `k` of `y`. -/
theorem ofFn_bx {k : ℕ} {y : List ℝ} (h : k ≤ y.length) : List.ofFn (bx k y) = y.take k :=
  ofFn_getD h

/-- The first `k` coordinates of a point in a path of `k` levels form a point of the set of the
path. -/
theorem bx_mem {path : Cert.Path} {k : ℕ} {y : List ℝ} (hk : path.length = k)
    (h : k ≤ y.length) (hy : InPath path y) : bx k y ∈ pathSet path k := by
  change InPath path (List.ofFn (bx k y))
  rw [ofFn_bx h, InPath.take hk.le]
  exact hy

/-- A boundary point of a covering of coordinate `k`: its counts are correct at `y ∈ ℝ^(k+1)`,
which lies over the path, and `y`'s last coordinate is the root of every alias. -/
def PtOK (path : Cert.Path) (k : ℕ) (fam : List KPoly) (p : Cert.Boundary × Cert.Counts)
    (y : List ℝ) : Prop :=
  Sees p.2 y ∧ y.length = k + 1 ∧ InPath path y ∧
    ∀ β ∈ p.1.aliases, Cert.isRootOf p.2 (k + 1) fam β.1 β.2 = true

variable {path : Cert.Path} {k : ℕ} {fam : List KPoly}

/-- For `k ≤ y.length` and `bx k y ∈ S`, the fibre of member `g` over the prefix of length `k` of
`y` is the polynomial `onBase fam S g` at the base point `bx k y`. -/
theorem famFibre_take {S : Set (Fin k → ℝ)} {y : List ℝ} (hy : k ≤ y.length) (hx : bx k y ∈ S)
    (g : ℕ) : famFibre fam g (y.take k) = onBase fam S g ⟨bx k y, hx⟩ := by
  simp only [onBase, ofFn_bx hy]

section Delineated

variable (hk : path.length = k) (D : RootStack (onBase fam (pathSet path k)))
include hk

/-- A boundary point at the stack root `i`. -/
def IdxOK (p : Cert.Boundary × Cert.Counts) (i : Fin D.count) : Prop :=
  ∃ y, PtOK path k fam p y ∧ ∃ hx : bx k y ∈ pathSet path k,
    y.getD k 0 = D.root i ⟨bx k y, hx⟩

omit hk in
/-- The counts of a boundary point are coherent (`Sees.coherent`). -/
theorem IdxOK.coherent {p : Cert.Boundary × Cert.Counts} {i : Fin D.count} (h : IdxOK D p i) :
    Cert.Coherent p.2 := by
  obtain ⟨y, ⟨hs, -⟩, -⟩ := h
  exact hs.coherent

omit hk in
/-- Each alias `β` of a boundary at stack root `i` describes that root: over every base point,
the `β.2`-th real root of member `β.1` is the `i`-th root function. -/
theorem IdxOK.alias {p : Cert.Boundary × Cert.Counts} {i : Fin D.count} (h : IdxOK D p i)
    {β : ℕ × ℕ} (hβ : β ∈ p.1.aliases) (x : pathSet path k) (t : ℝ) :
    IsIndexedRoot (onBase fam _ β.1 x) β.2 t ↔ D.root i x = t := by
  obtain ⟨y, ⟨hs, hlen, -, hal⟩, hx, ht⟩ := h
  have hroot := hs.isRootOf (hal β hβ)
  simp only [Nat.add_sub_cancel] at hroot
  rw [famFibre_take (by omega) hx, ht] at hroot
  obtain ⟨i', hi', hdesc, -⟩ := D.exists_index hroot
  rw [← (D.strictMono_root _).injective hi']
  exact hdesc x t

/-- A boundary with at least one alias whose point `y` satisfies `PtOK` lies at a stack root: the
last coordinate of `y` is the value of some root function at the base point formed by the first
`k` coordinates of `y`. -/
theorem exists_idxOK {p : Cert.Boundary × Cert.Counts} {y : List ℝ} (hp : PtOK path k fam p y)
    (hne : p.1.aliases ≠ []) : ∃ i, IdxOK D p i := by
  obtain ⟨hs, hlen, hpath, hal⟩ := hp
  obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil _ hne
  have hx := bx_mem hk (by omega) hpath
  have hroot := hs.isRootOf (hal β hβ)
  simp only [Nat.add_sub_cancel] at hroot
  rw [famFibre_take (by omega) hx] at hroot
  obtain ⟨i, hi, -⟩ := D.exists_index hroot
  exact ⟨i, y, ⟨hs, hlen, hpath, hal⟩, hx, hi.symm⟩

omit hk in
/-- A passed `Cert.isRootOf` check at a boundary at stack root `i` makes the `i`-th root function
the `a`-th real root of member `m` over every base point. -/
theorem IdxOK.isRootOf {p : Cert.Boundary × Cert.Counts} {i : Fin D.count} (h : IdxOK D p i)
    {m a : ℕ} (hc : Cert.isRootOf p.2 (k + 1) fam m a = true) (x : pathSet path k) :
    IsIndexedRoot (onBase fam _ m x) a (D.root i x) := by
  obtain ⟨y, ⟨hs, hlen, -, -⟩, hx, ht⟩ := h
  have hroot := hs.isRootOf hc
  simp only [Nat.add_sub_cancel] at hroot
  rw [famFibre_take (by omega) hx, ht] at hroot
  obtain ⟨i', hi', hdesc, -⟩ := D.exists_index (β := (m, a)) hroot
  rw [← (D.strictMono_root _).injective hi']
  exact (hdesc x _).2 rfl

omit hk in
private theorem below_onBase {S : Set (Fin k → ℝ)} {lo : Option (ℕ × ℕ)} {x : S} {t : ℝ} :
    Below (onBase fam S) lo x t ↔ Below (famFibre fam) lo (List.ofFn x.1) t := by
  rcases lo with _ | ⟨_, _⟩ <;> rfl

omit hk in
private theorem above_onBase {S : Set (Fin k → ℝ)} {hi : Option (ℕ × ℕ)} {x : S} {t : ℝ} :
    Above (onBase fam S) hi x t ↔ Above (famFibre fam) hi (List.ofFn x.1) t := by
  rcases hi with _ | ⟨_, _⟩ <;> rfl

omit hk in
/-- For a boundary at stack root `i`, a passed `Cert.aboveLo` check places the `i`-th root
function strictly above the lower bound `lo` over every base point; an absent bound holds
trivially. -/
theorem IdxOK.aboveLo {p : Cert.Boundary × Cert.Counts} {i : Fin D.count} (h : IdxOK D p i)
    {lo : Option (ℕ × ℕ)} (hc : Cert.aboveLo p.2 (k + 1) fam lo = true) (x : pathSet path k) :
    Below (onBase fam _) lo x (D.root i x) := by
  obtain ⟨y, ⟨hs, hlen, -, -⟩, hx, ht⟩ := h
  have hb := hs.aboveLo hc
  simp only [Nat.add_sub_cancel] at hb
  rw [← ofFn_bx (k := k) (y := y) (by omega), ht, ← below_onBase (x := ⟨bx k y, hx⟩)] at hb
  exact D.below_root hb x

omit hk in
/-- For a boundary at stack root `i`, a passed `Cert.belowHi` check places the `i`-th root
function strictly below the upper bound `hi` over every base point; an absent bound holds
trivially. -/
theorem IdxOK.belowHi {p : Cert.Boundary × Cert.Counts} {i : Fin D.count} (h : IdxOK D p i)
    {hi : Option (ℕ × ℕ)} (hc : Cert.belowHi p.2 (k + 1) fam hi = true) (x : pathSet path k) :
    Above (onBase fam _) hi x (D.root i x) := by
  obtain ⟨y, ⟨hs, hlen, -, -⟩, hx, ht⟩ := h
  have hb := hs.belowHi hc
  simp only [Nat.add_sub_cancel] at hb
  rw [← ofFn_bx (k := k) (y := y) (by omega), ht, ← above_onBase (x := ⟨bx k y, hx⟩)] at hb
  exact D.above_root hb x

omit hk in
/-- A passed `Cert.atLeastLo` check at a boundary at stack root `i` makes the lower bound `β` a
stack root `i' ≤ i`: over every base point, lying above `β` is lying above the `i'`-th root
function. -/
theorem IdxOK.atLeastLo {p : Cert.Boundary × Cert.Counts} {i : Fin D.count} (h : IdxOK D p i)
    {β : ℕ × ℕ} (hc : Cert.atLeastLo p.2 (k + 1) fam (some β) = true) :
    ∃ i', i' ≤ i ∧ ∀ x t, Below (onBase fam _) (some β) x t ↔ D.root i' x < t := by
  obtain ⟨y, ⟨hs, hlen, -, -⟩, hx, ht⟩ := h
  obtain ⟨s, hs', hsle⟩ := hs.atLeastLo hc
  simp only [Nat.add_sub_cancel] at hs' hsle
  rw [famFibre_take (by omega) hx] at hs'
  obtain ⟨i', hi', -, hb, -⟩ := D.exists_index hs'
  rw [← hi', ht, D.root_le_root_iff] at hsle
  exact ⟨i', hsle, hb⟩

omit hk in
/-- A passed `Cert.atMostHi` check at a boundary at stack root `i` makes the upper bound `β` a
stack root `i' ≥ i`: over every base point, lying below `β` is lying below the `i'`-th root
function. -/
theorem IdxOK.atMostHi {p : Cert.Boundary × Cert.Counts} {i : Fin D.count} (h : IdxOK D p i)
    {β : ℕ × ℕ} (hc : Cert.atMostHi p.2 (k + 1) fam (some β) = true) :
    ∃ i', i ≤ i' ∧ ∀ x t, Above (onBase fam _) (some β) x t ↔ t < D.root i' x := by
  obtain ⟨y, ⟨hs, hlen, -, -⟩, hx, ht⟩ := h
  obtain ⟨s, hs', hsle⟩ := hs.atMostHi hc
  simp only [Nat.add_sub_cancel] at hs' hsle
  rw [famFibre_take (by omega) hx] at hs'
  obtain ⟨i', hi', -, -, ha⟩ := D.exists_index hs'
  rw [← hi', ht, D.root_le_root_iff] at hsle
  exact ⟨i', hsle, ha⟩

end Delineated

/-- If `List.Forall₂ R l₁ l₂` and `l₁[i]? = some a`, then `l₂[i]? = some b` for some `b`
with `R a b`. -/
theorem forall₂_getElem? {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {i : ℕ} {a : α} (ha : l₁[i]? = some a) :
    ∃ b, l₂[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons hab _ ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ⊢; exact ⟨_, rfl, ha ▸ hab⟩
    | succ i => simpa using ih (by simpa using ha)

section Contains

variable (hk : path.length = k) (D : RootStack (onBase fam (pathSet path k)))

/-- A chain cell assigned to a child lies in the child's cell. Chain cell `2 i + 1` is the
boundary `ιs[i]`, chain cell `2 i` the sector between `ιs[i - 1]` and `ιs[i]`. -/
theorem contains_sound {pts : List (Cert.Boundary × Cert.Counts)} {ιs : List (Fin D.count)}
    (hrel : List.Forall₂ (IdxOK D) pts ιs) {ci : ℕ} {x : pathSet path k} {t : ℝ}
    (hcell : (ci % 2 = 1 ∧ (ιs.map (D.root · x))[ci / 2]? = some t) ∨
      (ci % 2 = 0 ∧ (∀ r, 0 < ci / 2 → (ιs.map (D.root · x))[ci / 2 - 1]? = some r → r < t) ∧
        ∀ r, (ιs.map (D.root · x))[ci / 2]? = some r → t < r))
    {cell : Cert.Cell} (h : Cert.contains (k + 1) fam pts ci cell = true) :
    (x, t) ∈ cell.toCell.set (onBase fam _) := by
  cases cell with
  | root m a =>
    simp only [Cert.contains, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hodd, h⟩ := h
    split at h
    · rename_i b cs hp
      obtain ⟨ι, hι, hok⟩ := forall₂_getElem? hrel hp
      rcases hcell with ⟨-, hget⟩ | ⟨heven, -⟩
      · simp only [List.getElem?_map, hι, Option.map_some, Option.some.injEq] at hget
        rw [← hget]
        exact hok.isRootOf D h x
      · omega
    · contradiction
  | sector lo hi =>
    simp only [Cert.contains] at h
    split at h
    · rename_i hodd
      simp only [beq_iff_eq] at hodd
      split at h
      · rename_i b cs hp
        obtain ⟨ι, hι, hok⟩ := forall₂_getElem? hrel hp
        simp only [Bool.and_eq_true] at h
        rcases hcell with ⟨-, hget⟩ | ⟨heven, -⟩
        · simp only [List.getElem?_map, hι, Option.map_some, Option.some.injEq] at hget
          rw [← hget]
          exact ⟨hok.aboveLo D h.1 x, hok.belowHi D h.2 x⟩
        · omega
      · contradiction
    · rename_i hodd
      simp only [beq_iff_eq] at hodd
      rcases hcell with ⟨hodd', -⟩ | ⟨-, hlo, hhi⟩
      · omega
      simp only [Bool.and_eq_true] at h
      obtain ⟨hl, hh⟩ := h
      refine ⟨?_, ?_⟩
      · match lo, hl with
        | none, _ => trivial
        | some β, hl =>
          by_cases hci : ci = 0
          · simp [hci] at hl
          · have hci' : (ci == 0) = false := by simpa using hci
            simp only [hci', Bool.false_eq_true, ite_false] at hl
            cases hp : pts[ci / 2 - 1]? with
            | none => simp [hp] at hl
            | some p =>
              obtain ⟨b, cs⟩ := p
              simp only [hp] at hl
              obtain ⟨ι, hι, hok⟩ := forall₂_getElem? hrel hp
              obtain ⟨i', hle, hb⟩ := hok.atLeastLo D hl
              have hpos : 0 < ci / 2 := by omega
              have := hlo (D.root ι x) hpos (by simp [List.getElem?_map, hι])
              exact (hb x t).2 (((D.root_le_root_iff x).2 hle).trans_lt this)
      · match hi, hh with
        | none, _ => trivial
        | some β, hh =>
          cases hp : pts[ci / 2]? with
          | none => simp [hp] at hh
          | some p =>
            obtain ⟨b, cs⟩ := p
            simp only [hp] at hh
            obtain ⟨ι, hι, hok⟩ := forall₂_getElem? hrel hp
            obtain ⟨i', hle, ha⟩ := hok.atMostHi D hh
            have := hhi (D.root ι x) (by simp [List.getElem?_map, hι])
            exact (ha x t).2 (this.trans_le ((D.root_le_root_iff x).2 hle))

end Contains

section Sector

variable (D : RootStack (onBase fam (pathSet path k)))

/-- If the indexed root `β` is the `i`-th root function over every base point, then `t` lies
strictly above `β` over `x` exactly when `D.root i x < t`, and strictly below it exactly when
`t < D.root i x`. -/
theorem below_iff_of_alias {β : ℕ × ℕ} {i : Fin D.count}
    (h : ∀ x t, IsIndexedRoot (onBase fam _ β.1 x) β.2 t ↔ D.root i x = t) :
    (∀ x t, Below (onBase fam _) (some β) x t ↔ D.root i x < t) ∧
      ∀ x t, Above (onBase fam _) (some β) x t ↔ t < D.root i x := by
  refine ⟨fun x t ↦ ⟨fun ⟨u, hu, hut⟩ ↦ ?_, fun h' ↦ ⟨_, (h x _).2 rfl, h'⟩⟩,
    fun x t ↦ ⟨fun ⟨u, hu, hut⟩ ↦ ?_, fun h' ↦ ⟨_, (h x _).2 rfl, h'⟩⟩⟩
  · exact ((h x u).1 hu).symm ▸ hut
  · exact ((h x u).1 hu).symm ▸ hut

/-- Let every point of `pts` be a boundary point at some stack root of `D` (`IdxOK`), and let
`boundPoint pts β` return the counts `cs` of the first point having `β` as an alias. Then for
some stack index `i`, over every base point `x`, the height `t` lies strictly above `β` exactly
when `D.root i x < t`, and strictly below `β` exactly when `t < D.root i x`. If moreover
`fam[g]? = some f` and `cs` records the count `c` for `f` at level `k + 1`, then at some base
point `x` (the base point of the chain point), `c` correctly reports the real roots of member
`g` over `x` relative to `D.root i x`. -/
theorem boundPoint_sound {pts : List (Cert.Boundary × Cert.Counts)}
    (hpts : ∀ p ∈ pts, ∃ i, IdxOK D p i) {β : ℕ × ℕ} {cs : Cert.Counts}
    (h : Cert.boundPoint pts β = some cs) {g : ℕ} {f : KPoly} (hf : fam[g]? = some f)
    {c : Count} (hc : Cert.lookup cs (k + 1) f = some c) :
    ∃ i : Fin D.count, (∀ x t, Below (onBase fam _) (some β) x t ↔ D.root i x < t) ∧
      (∀ x t, Above (onBase fam _) (some β) x t ↔ t < D.root i x) ∧
      ∃ x, CountOK c (onBase fam _ g x) (D.root i x) := by
  simp only [Cert.boundPoint, Option.map_eq_some_iff] at h
  obtain ⟨p, hfind, rfl⟩ := h
  have hβ : β ∈ p.1.aliases := by simpa using List.find?_some hfind
  obtain ⟨i, hi⟩ := hpts p (List.mem_of_find?_eq_some hfind)
  obtain ⟨hb, ha⟩ := below_iff_of_alias D (hi.alias D hβ)
  refine ⟨i, hb, ha, ?_⟩
  obtain ⟨y, ⟨hs, hlen, -, -⟩, hx, ht⟩ := hi
  have hcount := (hs (k + 1) f c (Cert.lookup_some hc)).2.2.2
  have hget : fam.getD g [] = f := by simp [List.getD_eq_getElem?_getD, hf]
  simp only [Nat.add_sub_cancel] at hcount
  rw [← hget, ← famFibre, famFibre_take (by omega) hx, ht] at hcount
  exact ⟨_, hcount⟩

end Sector

end HexCoveringsTheory
