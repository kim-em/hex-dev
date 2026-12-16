/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Basic

@[expose] public section

/-!
Gauss elimination by an equation linear in the eliminated variable.

When `b*x + c = 0`, with `b` a nonzero integer, is a top-level conjunct of `φ`,
then `∃ x, φ` is `φ[x := -c/b]`. The substitution is exact at every degree: an
atom `p ⋈ 0` becomes `b^e * p(-c/b) ⋈ 0`, a polynomial since `e` is at least the
degree of `p` in `x`, and of the same sign since `e` is even.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula ListPoly

namespace Gauss

/-- The polynomials `p` with `p = 0` a top-level conjunct of `φ`, or of `¬ φ`
when `neg` holds. -/
noncomputable def equations : Bool → Formula → List ListPoly
  | false, .atom p .eq => [p]
  | true, .atom p .ne => [p]
  | b, .not φ => equations (!b) φ
  | false, .and p q => equations false p ++ equations false q
  | true, .or p q => equations true p ++ equations true q
  | _, _ => []

/-- `equations b φ` prepended to `acc`, visiting each node once. -/
def equationsOnto : Bool → Formula → List ListPoly → List ListPoly
  | false, .atom p .eq, acc => p :: acc
  | true, .atom p .ne, acc => p :: acc
  | b, .not φ, acc => equationsOnto (!b) φ acc
  | false, .and p q, acc => equationsOnto false p (equationsOnto false q acc)
  | true, .or p q, acc => equationsOnto true p (equationsOnto true q acc)
  | _, _, acc => acc

theorem equationsOnto_eq (φ : Formula) :
    ∀ (b : Bool) (acc : List ListPoly), equationsOnto b φ acc = equations b φ ++ acc := by
  induction φ with
  | atom p c => intro b acc; cases b <;> cases c <;> rfl
  | tt => intro b acc; cases b <;> rfl
  | ff => intro b acc; cases b <;> rfl
  | not φ ih => intro b acc; simp only [equationsOnto, equations, ih]
  | and p q ihp ihq =>
    intro b acc
    cases b
    · simp only [equationsOnto, equations, ihp, ihq, List.append_assoc]
    · rfl
  | or p q ihp ihq =>
    intro b acc
    cases b
    · rfl
    · simp only [equationsOnto, equations, ihp, ihq, List.append_assoc]

/-- `equations` in time linear in the formula (`equations_eq_equationsImpl`); the
append-based form is quadratic on a left-deep chain. -/
def equationsImpl (b : Bool) (φ : Formula) : List ListPoly := equationsOnto b φ []

@[csimp] theorem equations_eq_equationsImpl : @equations = @equationsImpl := by
  funext b φ
  simp [equationsImpl, equationsOnto_eq]

/-- `m ^ k`, through `Nat.pow`, which the kernel evaluates in binary, except
for `m ≤ 1`: the kernel declines `Nat.pow` at a large exponent even when the
base is a unit, and the work estimate admits large exponents only there. -/
def natPow (m k : Nat) : Nat := if m ≤ 1 then (if k = 0 then 1 else m) else m ^ k

/-- `b ^ k`. -/
def ipow (b : Int) (k : Nat) : Int :=
  if b < 0 ∧ k % 2 = 1 then -((natPow b.natAbs k : Nat) : Int) else ((natPow b.natAbs k : Nat) : Int)

/-- `c ^ k` by repeated squaring, in `n` coordinates. The recursion depth is
bounded by `fuel`, which suffices when `k < 2 ^ fuel`. -/
def npow (n : Nat) (c : ListPoly) : Nat → Nat → ListPoly
  | 0, _ => const n 1
  | fuel + 1, k =>
    if k = 0 then const n 1 else
      let h := npow n c fuel (k / 2)
      if k % 2 = 0 then mul h h else mul (mul h h) c

/-- The monomial `a * y^e`. -/
def mono (e : List Nat) (a : Int) : ListPoly := if a = 0 then [] else [(e, a)]

/-- The even exponent `e` of the scaling `b^e` for `p`. -/
def scale (n : Nat) (p : ListPoly) : Nat := lastDegree n p + lastDegree n p % 2

/-- The image of the term `t = a * y^f * x^k` under `x := -c/b`, scaled by
`b^e`, given `nc = -c`: `a * b^(e-k) * y^f * nc^k`. -/
def row (n : Nat) (b : Int) (nc : ListPoly) (e : Nat) (t : MvPoly.Kernel.Term Int) : ListPoly :=
  let k := lastExp n t.1
  mul (mono (t.1.take n) (t.2 * ipow b (e - k))) (npow n nc k k)

/-- `b^e * p(-c/b)`, for `x` the coordinate `n` of `p`, a polynomial when `e`
is at least the degree of `p` in `x`. The rows are merged in balanced rounds. -/
def substWith (n : Nat) (b : Int) (c : ListPoly) (e : Nat) (p : ListPoly) : ListPoly :=
  let nc := neg c
  MvPoly.Kernel.mergeRows p.length (p.map (row n b nc e))

/-- `b^e * p(-c/b)` for `e = scale n p`. When `p` is free of `x`, `e = 0` and
the substitution only drops the last exponent of each term, which is done
directly rather than by `substWith`'s products. On a well-formed `p`, whose
exponent vectors have length `n + 1`, the result is canonical (`canon_subst`). -/
def subst (n : Nat) (b : Int) (c p : ListPoly) : ListPoly :=
  if lastDegree n p = 0 then MvPoly.Kernel.normalize (p.map fun t => (t.1.take n, t.2))
  else substWith n b c (scale n p) p

/-- Substitute `x := -c/b` exactly throughout a formula. -/
noncomputable def substFormula (n : Nat) (b : Int) (c : ListPoly) : Formula → Formula
  | .atom p cmp => mkAtom (subst n b c p) cmp
  | .tt => .tt
  | .ff => .ff
  | .not p => mkNot (substFormula n b c p)
  | .and p q => mkAnd (substFormula n b c p) (substFormula n b c q)
  | .or p q => mkOr (substFormula n b c p) (substFormula n b c q)

/-- `substFormula`, except that an atom free of `x` keeps its exponent vectors,
whose entry for `x` is zero, rather than dropping that entry: evaluation stops
at the last coordinate, so entries past it do not matter. `batch` substitutes
this way and `truncate` drops the eliminated coordinates once, at the end. -/
noncomputable def substKeep (n : Nat) (b : Int) (c : ListPoly) : Formula → Formula
  | .atom p cmp => mkAtom (if lastDegree n p = 0 then p else substWith n b c (scale n p) p) cmp
  | .tt => .tt
  | .ff => .ff
  | .not p => mkNot (substKeep n b c p)
  | .and p q => mkAnd (substKeep n b c p) (substKeep n b c q)
  | .or p q => mkOr (substKeep n b c p) (substKeep n b c q)

/-- Drop the exponent entries past the first `n` coordinates. -/
def truncate (n : Nat) : Formula → Formula
  | .atom p cmp => .atom (p.map fun t => (t.1.take n, t.2)) cmp
  | .tt => .tt
  | .ff => .ff
  | .not p => .not (truncate n p)
  | .and p q => .and (truncate n p) (truncate n q)
  | .or p q => .or (truncate n p) (truncate n q)

/-! # Shared powers

Compiled code substitutes through a table of the powers of `-c` that the rows
ask for, built once per pivot: each requested exponent, and each exponent its
repeated squaring passes through, is computed once and shared across rows and
atoms. The table is a binary trie of exponents (`PowTrie`), so a lookup of `c ^ k`
walks the `log k` steps its squaring takes, without hashing or comparing
exponents. `-c` itself is computed only if some atom contains `x`. -/

theorem npow_fuel (n : Nat) (c : ListPoly) :
    ∀ f f' k, k < 2 ^ f → k < 2 ^ f' → npow n c f k = npow n c f' k
  | 0, f', k, h, _ => by
    have hk : k = 0 := by rw [Nat.pow_zero] at h; omega
    subst hk; cases f' <;> simp [npow]
  | f + 1, 0, k, _, h' => by
    have hk : k = 0 := by rw [Nat.pow_zero] at h'; omega
    subst hk; simp [npow]
  | f + 1, f' + 1, k, h, h' => by
    simp only [npow]
    rw [npow_fuel n c f f' (k / 2) (by rw [Nat.pow_succ] at h; omega)
      (by rw [Nat.pow_succ] at h'; omega)]

/-- One step of `npow n c k k`, the power `c ^ k`, for `k ≠ 0`. -/
theorem npow_self (n : Nat) (c : ListPoly) {k : Nat} (hk : k ≠ 0) :
    npow n c k k = if k % 2 = 0 then mul (npow n c (k / 2) (k / 2)) (npow n c (k / 2) (k / 2))
      else mul (mul (npow n c (k / 2) (k / 2)) (npow n c (k / 2) (k / 2))) c := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [npow, Nat.add_one_ne_zero, ↓reduceIte]
  rw [npow_fuel n c j ((j + 1) / 2) ((j + 1) / 2)
    (Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self) Nat.lt_two_pow_self]

/-- A table of the powers `c ^ p` (`npow n c p p`), indexed by the binary digits of
`p`: the node of `p` has the nodes of `2p` and `2p + 1` as children, and the root
is the node of `1`. Repeated squaring of `c ^ q` passes through the prefixes
`q >>> i` of `q` and their even siblings, so the path from the root to `q` holds
exactly the powers its squaring needs, and paths with a common prefix share
them. -/
inductive PowTrie where
  | nil
  | node (v : ListPoly) (zero one : PowTrie)

namespace PowTrie

/-- Every node of `T`, taken as the node of `p`, holds `c ^ p`. -/
def Good (n : Nat) (c : ListPoly) : PowTrie → Nat → Prop
  | .nil, _ => True
  | .node v z o, p => v = npow n c p p ∧ Good n c z (2 * p) ∧ Good n c o (2 * p + 1)

/-- The power at the root of `T`, or `d ()` at an empty table: `d` is evaluated
only on a miss. -/
def val (d : Unit → ListPoly) : PowTrie → ListPoly
  | .node v _ _ => v
  | .nil => d ()

/-- `T`, or the single node `d ()` at an empty table. -/
def fill (d : Unit → ListPoly) : PowTrie → PowTrie
  | .nil => .node (d ()) .nil .nil
  | T => T

theorem val_eq {n : Nat} {c : ListPoly} {d : Unit → ListPoly} {T : PowTrie} {p : Nat}
    (hT : Good n c T p) (hd : d () = npow n c p p) : val d T = npow n c p p := by
  cases T with
  | nil => exact hd
  | node v z o => exact hT.1

theorem fill_good {n : Nat} {c : ListPoly} {d : Unit → ListPoly} {T : PowTrie} {p : Nat}
    (hT : Good n c T p) (hd : d () = npow n c p p) : Good n c (fill d T) p ∧ fill d T ≠ .nil := by
  cases T with
  | nil => exact ⟨⟨hd, trivial, trivial⟩, nofun⟩
  | node v z o => exact ⟨hT, nofun⟩

/-- `c ^ q` and `T` with the path to `q` filled in, for `T` the node of `q >>> i`:
descend through the digits `i - 1, …, 0` of `q`, computing each missing power
from its parent (a square) or from its even sibling (one more factor `c`). -/
def walk (n : Nat) (c : ListPoly) (q : Nat) : PowTrie → Nat → ListPoly × PowTrie
  | .nil, _ => (const n 1, .nil)
  | .node v z o, 0 => (v, .node v z o)
  | .node v z o, i + 1 =>
    let ze := val (fun _ => mul v v) z
    let z₁ := fill (fun _ => ze) z
    if (q >>> i) % 2 = 1 then
      let o₁ := fill (fun _ => mul ze c) o
      let r := walk n c q o₁ i
      (r.1, .node v z₁ r.2)
    else
      let r := walk n c q z₁ i
      (r.1, .node v r.2 o)

/-- `(walk n c q T i).1`, without rebuilding the path. -/
def walkVal (n : Nat) (c : ListPoly) (q : Nat) : PowTrie → Nat → ListPoly
  | .nil, _ => const n 1
  | .node v _ _, 0 => v
  | .node v z o, i + 1 =>
    let ze := val (fun _ => mul v v) z
    if (q >>> i) % 2 = 1 then walkVal n c q (fill (fun _ => mul ze c) o) i
    else walkVal n c q (fill (fun _ => ze) z) i

theorem walkVal_eq (n : Nat) (c : ListPoly) (q : Nat) :
    ∀ (i : Nat) (T : PowTrie), walkVal n c q T i = (walk n c q T i).1 := by
  intro i
  induction i with
  | zero => intro T; cases T <;> rfl
  | succ i ih =>
    intro T
    cases T with
    | nil => rfl
    | node v z o =>
      simp only [walkVal, walk]
      split <;> exact ih _

theorem walk_spec (n : Nat) (c : ListPoly) (q : Nat) :
    ∀ (i : Nat) (T : PowTrie), q >>> i ≠ 0 → T ≠ .nil → Good n c T (q >>> i) →
      (walk n c q T i).1 = npow n c q q ∧ (walk n c q T i).2 ≠ .nil ∧
        Good n c (walk n c q T i).2 (q >>> i) := by
  intro i
  induction i with
  | zero =>
    intro T _ hT hg
    cases T with
    | nil => exact absurd rfl hT
    | node v z o =>
      simp only [Nat.shiftRight_zero] at hg
      exact ⟨hg.1, nofun, hg⟩
  | succ i ih =>
    intro T hp hT hg
    cases T with
    | nil => exact absurd rfl hT
    | node v z o =>
      obtain ⟨hv, hz, ho⟩ := hg
      have hsplit : q >>> i = 2 * (q >>> (i + 1)) + (q >>> i) % 2 := by
        rw [Nat.shiftRight_succ]; omega
      have hpos : 2 * (q >>> (i + 1)) ≠ 0 := by omega
      have hsq : mul v v = npow n c (2 * (q >>> (i + 1))) (2 * (q >>> (i + 1))) := by
        rw [npow_self n c hpos, hv]
        simp only [show 2 * (q >>> (i + 1)) % 2 = 0 by omega,
          show 2 * (q >>> (i + 1)) / 2 = q >>> (i + 1) by omega, ↓reduceIte]
      have hze := val_eq (d := fun _ => mul v v) hz hsq
      obtain ⟨hz₁, hz₁n⟩ := fill_good (d := fun _ => val (fun _ => mul v v) z) hz hze
      simp only [walk]
      split
      · rename_i hb
        have hq : q >>> i = 2 * (q >>> (i + 1)) + 1 := by omega
        have hodd : mul (val (fun _ => mul v v) z) c = npow n c (q >>> i) (q >>> i) := by
          rw [hze, hq, npow_self n c (show 2 * (q >>> (i + 1)) + 1 ≠ 0 by omega),
            npow_self n c hpos]
          simp only [show (2 * (q >>> (i + 1)) + 1) % 2 = 1 by omega,
            show (2 * (q >>> (i + 1)) + 1) / 2 = q >>> (i + 1) by omega,
            show 2 * (q >>> (i + 1)) % 2 = 0 by omega,
            show 2 * (q >>> (i + 1)) / 2 = q >>> (i + 1) by omega, ↓reduceIte, Nat.one_ne_zero]
        have ho' : Good n c o (q >>> i) := by rw [hq]; exact ho
        obtain ⟨ho₁, ho₁n⟩ := fill_good (d := fun _ => mul (val (fun _ => mul v v) z) c) ho' hodd
        obtain ⟨h1, h2, h3⟩ := ih _ (by omega) ho₁n ho₁
        refine ⟨h1, nofun, hv, hz₁, ?_⟩
        rw [← hq]; exact h3
      · rename_i hb
        have hq : q >>> i = 2 * (q >>> (i + 1)) := by omega
        obtain ⟨h1, h2, h3⟩ := ih _ (by omega) hz₁n (by rw [hq]; exact hz₁)
        refine ⟨h1, nofun, hv, ?_, ho⟩
        rw [← hq]; exact h3

/-- The root: the node of `1`, holding `c ^ 1` as `npow` forms it. -/
def root (n : Nat) (c : ListPoly) : PowTrie := .node (mul (mul (const n 1) (const n 1)) c) .nil .nil

theorem root_good (n : Nat) (c : ListPoly) : Good n c (root n c) 1 :=
  ⟨by simp [npow], trivial, trivial⟩

theorem shiftRight_log2 {q : Nat} (hq : q ≠ 0) : q >>> q.log2 = 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.one_mul]; exact Nat.log2_self_le hq
  · rw [show 1 + 1 = 2 by rfl, Nat.mul_comm, ← Nat.pow_succ]; exact Nat.lt_log2_self

/-- `T`, or the root at an empty table. -/
def orRoot (n : Nat) (c : ListPoly) : PowTrie → PowTrie
  | .nil => root n c
  | T => T

/-- `c ^ q` from a table rooted at the node of `1`: `O(log q)` steps. -/
def pow (n : Nat) (c : ListPoly) (T : PowTrie) (q : Nat) : ListPoly :=
  if q = 0 then const n 1 else walkVal n c q T q.log2

/-- `T` with the path to `q` filled in. -/
def insert (n : Nat) (c : ListPoly) (T : PowTrie) (q : Nat) : PowTrie :=
  if q = 0 then T else (walk n c q T q.log2).2

/-- A table of powers of `c`: rooted at the node of `1`, every node correct. -/
def Table (n : Nat) (c : ListPoly) (T : PowTrie) : Prop := T ≠ .nil ∧ Good n c T 1

theorem pow_eq {n : Nat} {c : ListPoly} {T : PowTrie} (hT : Table n c T) (q : Nat) :
    pow n c T q = npow n c q q := by
  unfold pow
  split
  · subst_vars; simp [npow]
  · rename_i hq
    have h1 := shiftRight_log2 hq
    rw [walkVal_eq]
    exact (walk_spec n c q _ T (by rw [h1]; omega) hT.1 (by rw [h1]; exact hT.2)).1

theorem insert_table {n : Nat} {c : ListPoly} {T : PowTrie} (hT : Table n c T) (q : Nat) :
    Table n c (insert n c T q) := by
  unfold insert
  split
  · exact hT
  · rename_i hq
    have h1 := shiftRight_log2 hq
    obtain ⟨_, h2, h3⟩ := walk_spec n c q _ T (by rw [h1]; omega) hT.1 (by rw [h1]; exact hT.2)
    exact ⟨h2, by rw [← h1]; exact h3⟩

theorem foldl_insert {n : Nat} {c : ListPoly} (ts : List (MvPoly.Kernel.Term Int)) (m : Nat) :
    ∀ {T : PowTrie}, Table n c T → Table n c (ts.foldl (fun T t => insert n c T (lastExp m t.1)) T) := by
  induction ts with
  | nil => intro T hT; exact hT
  | cons t ts ih => intro T hT; exact ih (insert_table hT _)

end PowTrie

/-- `a` plus the number of terms of `φ` that contain `x`, counted until it reaches `2`. -/
def xTerms (n : Nat) : Formula → Nat → Nat
  | .atom p _, a => p.foldl (fun a t => if lastExp n t.1 = 0 then a else a + 1) a
  | .tt, a | .ff, a => a
  | .not p, a => xTerms n p a
  | .and p q, a | .or p q, a =>
    let a := xTerms n p a
    if 2 ≤ a then a else xTerms n q a

/-- Whether at least two terms of `φ` contain `x`, so that a table of powers can be
shared. -/
def shares (n : Nat) (φ : Formula) : Bool := 2 ≤ xTerms n φ 0

/-- The table of the powers of `nc` that `substFormula n b c φ` asks for, with
`nc = -c`: the exponents of `x` in the atoms of `φ` that contain it. `nc` is
forced only at the first such atom. -/
def powTable (n : Nat) (nc : Thunk ListPoly) (φ : Formula) : PowTrie :=
  (Formula.polys φ).foldl (fun T p =>
    if lastDegree n p = 0 then T
    else
      p.foldl (fun T t => PowTrie.insert n nc.get T (lastExp n t.1)) (PowTrie.orRoot n nc.get T))
    .nil

/-- A table of powers of `c`, or the empty table, which holds nothing. -/
def PowTable (n : Nat) (c : ListPoly) (T : PowTrie) : Prop := T = .nil ∨ PowTrie.Table n c T

theorem powTable_spec (n : Nat) (nc : Thunk ListPoly) (φ : Formula) :
    PowTable n nc.get (powTable n nc φ) := by
  unfold powTable
  generalize (Formula.polys φ) = ps
  suffices ∀ T, PowTable n nc.get T → PowTable n nc.get (ps.foldl (fun T p =>
      if lastDegree n p = 0 then T
      else
        p.foldl (fun T t => PowTrie.insert n nc.get T (lastExp n t.1)) (PowTrie.orRoot n nc.get T)) T)
    from this _ (Or.inl rfl)
  induction ps with
  | nil => intro T hT; exact hT
  | cons p ps ih =>
    intro T hT
    apply ih
    dsimp only
    split
    · exact hT
    · have h0 : PowTrie.Table n nc.get (PowTrie.orRoot n nc.get T) := by
        cases T with
        | nil => exact ⟨nofun, PowTrie.root_good n nc.get⟩
        | node v z o => exact hT.resolve_left nofun
      exact Or.inr (PowTrie.foldl_insert _ _ h0)

/-- `row`, reading the power of `nc` from `T`. -/
def rowWith (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) (e : Nat)
    (t : MvPoly.Kernel.Term Int) : ListPoly :=
  let k := lastExp n t.1
  mul (mono (t.1.take n) (t.2 * ipow b (e - k)))
    (match T with
     | .nil => npow n nc.get k k
     | T => PowTrie.pow n nc.get T k)

theorem rowWith_eq {n : Nat} {b : Int} {nc : Thunk ListPoly} {T : PowTrie}
    (hT : PowTable n nc.get T) (e : Nat) (t : MvPoly.Kernel.Term Int) :
    rowWith n b nc T e t = row n b nc.get e t := by
  simp only [rowWith, row]
  cases T with
  | nil => rfl
  | node v z o =>
    dsimp only
    rw [PowTrie.pow_eq (hT.resolve_left nofun)]

/-- `substWith n b c (scale n p) p`, given `nc` evaluating to `-c` and a table of
its powers. -/
def substWithTable (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie)
    (p : ListPoly) : ListPoly :=
  MvPoly.Kernel.mergeRows p.length (p.map (rowWith n b nc T (scale n p)))

/-- `-c`, deferred. -/
def negThunk (c : ListPoly) : Thunk ListPoly := Thunk.mk fun _ => neg c

theorem substWithTable_eq {n : Nat} {b : Int} {c : ListPoly} {T : PowTrie}
    (hT : PowTable n (negThunk c).get T) (p : ListPoly) :
    substWithTable n b (negThunk c) T p = substWith n b c (scale n p) p := by
  simp only [substWithTable, substWith]
  congr 1
  exact List.map_congr_left fun t _ => rowWith_eq hT _ t

/-- `substFormula`, given `nc` evaluating to `-c` and a table of its powers. -/
def substFormulaWith (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) :
    Formula → Formula
  | .atom p cmp => mkAtom (if lastDegree n p = 0 then
      MvPoly.Kernel.normalize (p.map fun t => (t.1.take n, t.2))
      else substWithTable n b nc T p) cmp
  | .tt => .tt
  | .ff => .ff
  | .not p => mkNot (substFormulaWith n b nc T p)
  | .and p q => mkAnd (substFormulaWith n b nc T p) (substFormulaWith n b nc T q)
  | .or p q => mkOr (substFormulaWith n b nc T p) (substFormulaWith n b nc T q)

/-- `substKeep`, given `nc` evaluating to `-c` and a table of its powers. -/
def substKeepWith (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) :
    Formula → Formula
  | .atom p cmp => mkAtom (if lastDegree n p = 0 then p else substWithTable n b nc T p) cmp
  | .tt => .tt
  | .ff => .ff
  | .not p => mkNot (substKeepWith n b nc T p)
  | .and p q => mkAnd (substKeepWith n b nc T p) (substKeepWith n b nc T q)
  | .or p q => mkOr (substKeepWith n b nc T p) (substKeepWith n b nc T q)

theorem substFormulaWith_eq {n : Nat} {b : Int} {c : ListPoly} {T : PowTrie}
    (hT : PowTable n (negThunk c).get T) (φ : Formula) :
    substFormulaWith n b (negThunk c) T φ = substFormula n b c φ := by
  induction φ with
  | atom p cmp =>
    simp only [substFormulaWith, substFormula, subst]
    split
    · rfl
    · rw [substWithTable_eq hT]
  | tt | ff => rfl
  | not p ih => simp only [substFormulaWith, substFormula, ih]
  | and p q ihp ihq | or p q ihp ihq => simp only [substFormulaWith, substFormula, ihp, ihq]

theorem substKeepWith_eq {n : Nat} {b : Int} {c : ListPoly} {T : PowTrie}
    (hT : PowTable n (negThunk c).get T) (φ : Formula) :
    substKeepWith n b (negThunk c) T φ = substKeep n b c φ := by
  induction φ with
  | atom p cmp =>
    simp only [substKeepWith, substKeep]
    split
    · rfl
    · rw [substWithTable_eq hT]
  | tt | ff => rfl
  | not p ih => simp only [substKeepWith, substKeep, ih]
  | and p q ihp ihq | or p q ihp ihq => simp only [substKeepWith, substKeep, ihp, ihq]

/-- `substFormula` with `-c` computed at most once and its powers shared when at
least two terms contain `x` (`substFormula_eq_substFormulaImpl`). -/
def substFormulaImpl (n : Nat) (b : Int) (c : ListPoly) (φ : Formula) : Formula :=
  if shares n φ then
    let nc := negThunk c
    substFormulaWith n b nc (powTable n nc φ) φ
  else substFormulaWith n b (Thunk.pure (neg c)) .nil φ

/-- `substKeep` with `-c` computed at most once and its powers shared when at least
two terms contain `x` (`substKeep_eq_substKeepImpl`). -/
def substKeepImpl (n : Nat) (b : Int) (c : ListPoly) (φ : Formula) : Formula :=
  if shares n φ then
    let nc := negThunk c
    substKeepWith n b nc (powTable n nc φ) φ
  else substKeepWith n b (Thunk.pure (neg c)) .nil φ

@[csimp] theorem substFormula_eq_substFormulaImpl : @substFormula = @substFormulaImpl := by
  funext n b c φ
  unfold substFormulaImpl
  split
  · exact (substFormulaWith_eq (powTable_spec n (negThunk c) φ) φ).symm
  · exact (substFormulaWith_eq (c := c) (Or.inl rfl) φ).symm

@[csimp] theorem substKeep_eq_substKeepImpl : @substKeep = @substKeepImpl := by
  funext n b c φ
  unfold substKeepImpl
  split
  · exact (substKeepWith_eq (powTable_spec n (negThunk c) φ) φ).symm
  · exact (substKeepWith_eq (c := c) (Or.inl rfl) φ).symm

/-! # Work estimate

The estimate is a guard, not a proof obligation; it only has to be cheap in
the kernel, so it uses `Nat` division and comparison and forms no large power. -/

/-- `min (a * b) (cap + 1)`. -/
def capMul (cap a b : Nat) : Nat :=
  if a = 0 then 0 else if cap / a < b then cap + 1 else min (a * b) (cap + 1)

theorem capMul_eq (cap a b : Nat) : capMul cap a b = min (a * b) (cap + 1) := by
  unfold capMul
  split
  · subst_vars; simp
  · split
    · rename_i ha h
      have h' := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero ha)).1 h
      rw [Nat.mul_comm] at h'
      generalize a * b = x at *
      omega
    · rfl

/-- `min (a ^ k) (cap + 1)`, by multiplying until the cap is passed. -/
noncomputable def capPow (cap a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => if a ≤ 1 then a else go k (min a (cap + 1))
where
  /-- `acc` is `a ^ j` for the `j` multiplications done so far. -/
  go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => if cap < acc then cap + 1 else go k (capMul cap acc a)

theorem capPow_go (cap a : Nat) (ha : 2 ≤ a) :
    ∀ k j, capPow.go cap a k (min (a ^ j) (cap + 1)) = min (a ^ (j + k)) (cap + 1)
  | 0, j => rfl
  | k + 1, j => by
    simp only [capPow.go]
    split
    · have : a ^ j ≤ a ^ (j + (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hj : min (a ^ j) (cap + 1) = a ^ j := by omega
      rw [capMul_eq, hj, ← Nat.pow_succ, capPow_go cap a ha k (j + 1),
        show j + 1 + k = j + (k + 1) by omega]

theorem capPow_eq (cap a k : Nat) : capPow cap a k = min (a ^ k) (cap + 1) := by
  cases k with
  | zero => simp [capPow]
  | succ k =>
    simp only [capPow]
    split
    · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp <;> omega
    · have h := capPow_go cap a (by omega) k 1
      rw [Nat.pow_one] at h
      rw [h, Nat.add_comm 1 k]

/-- `a ^ k` when it is at most `cap`, otherwise `none`, for `1 ≤ a ≤ cap`, by
repeated squaring: `O(log k)` steps, returning as soon as a partial power would
pass `cap`. As in `capMul`, each step first compares by a division of `cap`, and
multiplies only when the product is at most `cap`. -/
def capPowSq (cap a k : Nat) : Option Nat :=
  if _h : k = 0 then some 1 else
    match capPowSq cap a (k / 2) with
    | none => none
    | some s =>
      if cap / s < s then none
      else
        let s2 := s * s
        if k % 2 = 0 then some s2
        else if cap / s2 < a then none else some (s2 * a)
termination_by k
decreasing_by omega

theorem capPowSq_eq (cap a : Nat) (ha : 1 ≤ a) (hc : 1 ≤ cap) (k : Nat) :
    capPowSq cap a k = if a ^ k ≤ cap then some (a ^ k) else none := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [capPowSq]
    split
    · subst_vars; simp [hc]
    · rename_i hk
      have hhalf : a ^ (k / 2) ≤ a ^ k := Nat.pow_le_pow_right ha (by omega)
      have hsq : a ^ (k / 2 + k / 2) ≤ a ^ k := Nat.pow_le_pow_right ha (by omega)
      have e1 : cap / a ^ (k / 2) < a ^ (k / 2) ↔ cap < a ^ (k / 2 + k / 2) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), Nat.pow_add]
      have e2 : cap / (a ^ (k / 2) * a ^ (k / 2)) < a ↔ cap < a ^ (k / 2 + k / 2 + 1) := by
        rw [← Nat.pow_add, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), Nat.pow_succ,
          Nat.mul_comm]
      rw [ih (k / 2) (by omega)]
      by_cases h1 : a ^ (k / 2) ≤ cap
      · simp only [h1, ↓reduceIte, e1, e2]
        by_cases h2 : cap < a ^ (k / 2 + k / 2)
        · simp only [h2, ↓reduceIte, show ¬a ^ k ≤ cap by omega]
        · simp only [h2, ↓reduceIte, ← Nat.pow_add]
          split
          · rw [show k / 2 + k / 2 = k by omega] at h2 ⊢
            simp only [show a ^ k ≤ cap by omega, ↓reduceIte]
          · rw [← Nat.pow_succ]
            simp only [show (k / 2 + k / 2).succ = k by omega, show k / 2 + k / 2 + 1 = k by omega]
            by_cases h3 : a ^ k ≤ cap
            · simp only [h3, show ¬cap < a ^ k by omega, ↓reduceIte]
            · simp only [h3, show cap < a ^ k by omega, ↓reduceIte]
      · simp only [h1, show ¬a ^ k ≤ cap by omega, ↓reduceIte]

/-- `capPow` by `capPowSq` (`capPow_eq_capPowLarge`). For `2 ≤ a`, an exponent
past the bit length of `cap` saturates (`a ^ k ≥ 2 ^ k > cap`), so repeated
squaring only runs on exponents of at most that bit length. -/
def capPowLarge (cap a k : Nat) : Nat :=
  if k = 0 then 1 else if a ≤ 1 then a else if cap < a then cap + 1
  else if cap.log2 < k then cap + 1
  else match capPowSq cap a k with
    | some v => v
    | none => cap + 1

/-- `capPow`'s loop, as a computable copy for short exponents. -/
def capPowShort (cap a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => if a ≤ 1 then a else go k (min a (cap + 1))
where
  /-- `capPow.go`. -/
  go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => if cap < acc then cap + 1 else go k (capMul cap acc a)

theorem capPowShort_eq (cap a k : Nat) : capPowShort cap a k = capPow cap a k := by
  have hgo : ∀ k acc, capPowShort.go cap a k acc = capPow.go cap a k acc := by
    intro k
    induction k with
    | zero => intro acc; rfl
    | succ k ih => intro acc; simp only [capPowShort.go, capPow.go, ih]
  cases k with
  | zero => rfl
  | succ k => simp only [capPowShort, capPow, hgo]

/-- `capPow`: its own loop below exponent 8, `capPowLarge` from there
(`capPow_eq_capPowImpl`). -/
def capPowImpl (cap a k : Nat) : Nat :=
  if k < 8 then capPowShort cap a k else capPowLarge cap a k

theorem capPow_eq_capPowLarge (cap a k : Nat) : capPow cap a k = capPowLarge cap a k := by
  rw [capPow_eq, capPowLarge]
  split
  · subst_vars; simp
  · split
    · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · rw [Nat.zero_pow (by omega)]; simp
      · simp
    · rename_i hk0 ha1
      have hak : a ≤ a ^ k := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ a) (by omega : 1 ≤ k)
        rwa [Nat.pow_one] at this
      split
      · omega
      · split
        · rename_i hk
          have h1 : cap < 2 ^ (cap.log2 + 1) := Nat.lt_log2_self
          have h2 : 2 ^ (cap.log2 + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
          have h3 : 2 ^ k ≤ a ^ k := Nat.pow_le_pow_left (by omega) k
          omega
        · rw [capPowSq_eq _ _ (by omega) (by omega)]
          by_cases h : a ^ k ≤ cap
          · simp only [h, ↓reduceIte]; omega
          · simp only [h, ↓reduceIte]; omega

@[csimp] theorem capPow_eq_capPowImpl : @capPow = @capPowImpl := by
  funext cap a k
  rw [capPowImpl]
  split
  · rw [capPowShort_eq]
  · rw [capPow_eq_capPowLarge]

/-- The number of 64-bit words of `v`, at least one. -/
noncomputable def words (v : Nat) : Nat := go v v 1
where
  go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, v, acc => if v < 18446744073709551616 then acc else go fuel (v / 18446744073709551616) (acc + 1)

/-- The bit length of `v`. -/
noncomputable def bitLen (v : Nat) : Nat := go v v 0
where
  go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, v, acc => if v = 0 then acc else go fuel (v / 2) (acc + 1)

theorem log2_div_two (v : Nat) : (v / 2).log2 = v.log2 - 1 := by
  rw [Nat.log2_def v]
  split
  · omega
  · rw [show v / 2 = 0 by omega, Nat.log2_zero]

theorem log2_div_pow (v j : Nat) : (v / 2 ^ j).log2 = v.log2 - j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, log2_div_two, ih]; omega

theorem words_go (fuel v acc : Nat) (h : v ≤ fuel) : words.go fuel v acc = acc + v.log2 / 64 := by
  induction fuel generalizing v acc with
  | zero => rw [show v = 0 by omega]; simp [words.go, Nat.log2_zero]
  | succ fuel ih =>
    have hL : (18446744073709551616 : Nat) = 2 ^ 64 := by decide
    simp only [words.go]
    split
    · by_cases hv : v = 0
      · subst hv; simp [Nat.log2_zero]
      · have : v.log2 < 64 := (Nat.log2_lt hv).2 (by omega)
        omega
    · rename_i hv
      have h64 : 64 ≤ v.log2 := (Nat.le_log2 (by omega)).2 (by omega)
      rw [ih _ _ (by omega), hL, log2_div_pow]
      omega

theorem bitLen_go (fuel v acc : Nat) (h : v ≤ fuel) :
    bitLen.go fuel v acc = acc + (if v = 0 then 0 else v.log2 + 1) := by
  induction fuel generalizing v acc with
  | zero => rw [show v = 0 by omega]; simp [bitLen.go]
  | succ fuel ih =>
    simp only [bitLen.go]
    split
    · simp [*]
    · rename_i hv
      rw [ih _ _ (by omega), Nat.log2_def v]
      by_cases h2 : 2 ≤ v
      · simp only [h2, show ¬v / 2 = 0 by omega, ↓reduceIte]; omega
      · simp only [h2, show v / 2 = 0 by omega, ↓reduceIte]

/-- `words` through the compiled `Nat.log2` (`words_eq_wordsImpl`). -/
def wordsImpl (v : Nat) : Nat := v.log2 / 64 + 1

/-- `bitLen` through the compiled `Nat.log2` (`bitLen_eq_bitLenImpl`). -/
def bitLenImpl (v : Nat) : Nat := if v = 0 then 0 else v.log2 + 1

@[csimp] theorem words_eq_wordsImpl : @words = @wordsImpl := by
  funext v
  rw [words, words_go _ _ _ (Nat.le_refl v), wordsImpl, Nat.add_comm]

@[csimp] theorem bitLen_eq_bitLenImpl : @bitLen = @bitLenImpl := by
  funext v
  rw [bitLen, bitLen_go _ _ _ (Nat.le_refl v), bitLenImpl, Nat.zero_add]

/-- The words a coefficient gains per multiplication by a factor bounded by
`v`: none when `v ≤ 1`. -/
def growth (v : Nat) : Nat := if v ≤ 1 then 0 else words v

/-- The work of one row, for `c` of `tc` terms and largest coefficient `cmax`
and a pivot coefficient gaining `bw` words per power: the product terms
`tc^k`, times the multiplications of repeated squaring, times the coefficient
words of `b^(e-k)` and of `(tc * cmax)^k`. -/
def rowWork (cap tc cmax bw e k : Nat) : Nat :=
  let coeffWords := bw * (e - k) + growth (tc * cmax) * k + 1
  capMul cap (capMul cap (capPow cap (max tc 1) k) (2 * bitLen k + 1)) coeffWords

/-- The work of `subst n b c p`, capped at `cap + 1`. -/
def work (n cap tc cmax bw : Nat) (p : ListPoly) : Nat :=
  let e := scale n p
  p.foldr (fun t w => min (cap + 1) (w + rowWork cap tc cmax bw e (lastExp n t.1))) 0

/-- The work of `substFormula n b c`, over every atom occurrence, capped at
`cap + 1`. -/
noncomputable def formulaWork (n cap : Nat) (b : Int) (c : ListPoly) (φ : Formula) : Nat :=
  let cmax := c.foldr (fun t m => max t.2.natAbs m) 0
  (Formula.polys φ).foldr
    (fun p w => min (cap + 1) (w + work n cap c.length cmax (growth b.natAbs) p)) 0

/-- `min C (acc + (xs.map f).sum)` for `acc ≤ C`, stopping once `C` is reached. -/
def satSum {α : Type} (C : Nat) (f : α → Nat) (acc : Nat) : List α → Nat
  | [] => acc
  | x :: xs => if C ≤ acc then C else satSum C f (min C (acc + f x)) xs

theorem satSum_eq {α : Type} (C : Nat) (f : α → Nat) (xs : List α) :
    ∀ acc, acc ≤ C → satSum C f acc xs = min C (acc + (xs.map f).sum) := by
  induction xs with
  | nil => intro acc h; simp [satSum]; omega
  | cons x xs ih =>
    intro acc h
    simp only [satSum, List.map_cons, List.sum_cons]
    split
    · omega
    · rw [ih _ (Nat.min_le_left _ _)]
      omega

theorem foldr_capAdd {α : Type} (C : Nat) (f : α → Nat) (xs : List α) :
    xs.foldr (fun x w => min C (w + f x)) 0 = min C (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, ih, List.map_cons, List.sum_cons]; omega

/-- The pairs `(scale n p, lastExp n t.1)` over the terms `t` of the atom
polynomials `p` of `φ`, in order: the part of `formulaWork`'s input that does
not depend on the pivot. -/
def rowExps (n : Nat) (φ : Formula) : List (Nat × Nat) :=
  (Formula.polys φ).flatMap fun p => let e := scale n p; p.map fun t => (e, lastExp n t.1)

/-- `rowWork` of a row of exponent `k` in an atom of scale `e`, given the pivot
statistics `a = max tc 1`, `bw = growth b.natAbs` and `g = growth (tc * cmax)`. -/
def rowCost (cap a bw g e k : Nat) : Nat :=
  capMul cap (capMul cap (capPow cap a k) (2 * bitLen k + 1)) (bw * (e - k) + g * k + 1)

/-- `formulaWork` from the pivot `(b, c)` and `rowExps n φ`, with the pivot
statistics computed once and the scan stopped once the cap is passed
(`formulaWork_eq_workOf`). -/
def workOf (cap : Nat) (b : Int) (c : ListPoly) (ks : List (Nat × Nat)) : Nat :=
  let tc := c.length
  let cmax := c.foldr (fun t m => max t.2.natAbs m) 0
  let bw := growth b.natAbs
  let a := max tc 1
  let g := growth (tc * cmax)
  satSum (cap + 1) (fun ek : Nat × Nat => rowCost cap a bw g ek.1 ek.2) 0 ks

theorem formulaWork_eq_workOf (n cap : Nat) (b : Int) (c : ListPoly) (φ : Formula) :
    formulaWork n cap b c φ = workOf cap b c (rowExps n φ) := by
  simp only [formulaWork, workOf, rowExps, work, rowWork, rowCost]
  rw [satSum_eq _ _ _ _ (Nat.zero_le _), Nat.zero_add, foldr_capAdd]
  simp only [foldr_capAdd]
  generalize Formula.polys φ = ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_map]
    rw [show ∀ x y : Nat, min (cap + 1) (min (cap + 1) x + y) = min (cap + 1) (x + y)
      from fun _ _ => by omega]
    simp only [Function.comp_def] at ih ⊢
    omega

/-- `min (cap + 1) (acc + Σ r e k)` over the rows of the atoms `ps`, for
`acc ≤ cap + 1`, without building `rowExps`, stopping once the cap is passed. -/
def workFused (n cap : Nat) (r : Nat → Nat → Nat) (acc : Nat) : List ListPoly → Nat
  | [] => acc
  | p :: ps =>
    if cap + 1 ≤ acc then cap + 1 else
      let e := scale n p
      workFused n cap r
        (satSum (cap + 1) (fun t : MvPoly.Kernel.Term Int => r e (lastExp n t.1)) acc p) ps

theorem workFused_eq (n cap : Nat) (r : Nat → Nat → Nat) :
    ∀ (ps : List ListPoly) (acc : Nat), acc ≤ cap + 1 →
      workFused n cap r acc ps = satSum (cap + 1) (fun ek : Nat × Nat => r ek.1 ek.2) acc
        (ps.flatMap fun p => let e := scale n p; p.map fun t => (e, lastExp n t.1)) := by
  intro ps
  induction ps with
  | nil => intro acc _; simp [workFused, satSum]
  | cons p ps ih =>
    intro acc h
    have hs := satSum_eq (cap + 1) (fun t : MvPoly.Kernel.Term Int => r (scale n p) (lastExp n t.1))
      p acc h
    simp only [workFused]
    split
    · rw [satSum_eq _ _ _ _ h]; omega
    · have hle : satSum (cap + 1) (fun t : MvPoly.Kernel.Term Int => r (scale n p) (lastExp n t.1))
          acc p ≤ cap + 1 := by
        rw [hs]; exact Nat.min_le_left _ _
      rw [ih _ hle, satSum_eq _ _ _ _ hle,
        satSum_eq _ (fun ek : Nat × Nat => r ek.1 ek.2) _ _ h, hs]
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
        Function.comp_def]
      omega

/-- `formulaWork` in one fused saturating pass (`formulaWork_eq_formulaWorkImpl`). -/
def formulaWorkImpl (n cap : Nat) (b : Int) (c : ListPoly) (φ : Formula) : Nat :=
  let tc := c.length
  let cmax := c.foldr (fun t m => max t.2.natAbs m) 0
  let bw := growth b.natAbs
  let a := max tc 1
  let g := growth (tc * cmax)
  workFused n cap (rowCost cap a bw g) 0 (Formula.polys φ)

@[csimp] theorem formulaWork_eq_formulaWorkImpl : @formulaWork = @formulaWorkImpl := by
  funext n cap b c φ
  rw [formulaWork_eq_workOf, formulaWorkImpl, workFused_eq _ _ _ _ _ (Nat.zero_le _)]
  rfl

/-! # Pivots -/

/-- The pivot data `(b, c)` of `p = b*x + c`, for `x` the coordinate `n`, when
`b` is a nonzero integer. -/
def linear? (n : Nat) (p : ListPoly) : Option (Int × ListPoly) :=
  if lastDegree n p = 1 then
    match constVal? (coeff n 1 p) with
    | some b => if b = 0 then none else some (b, coeff n 0 p)
    | none => none
  else none

/-- Substitute the first pivot among `ps` whose work fits the remaining `cap`
and whose result satisfies `fits`. Each attempt spends its work. -/
noncomputable def tryPivots (n : Nat) (fits : Formula → Bool) (φ : Formula) :
    Nat → List ListPoly → Option Formula
  | _, [] => none
  | cap, p :: ps =>
    match linear? n p with
    | some (b, c) =>
      let w := formulaWork n cap b c φ
      if w ≤ cap then
        let ψ := substFormula n b c φ
        if fits ψ then some ψ else tryPivots n fits φ (cap - w) ps
      else tryPivots n fits φ cap ps
    | none => tryPivots n fits φ cap ps

/-- `tryPivots`. The first linear pivot is estimated in one fused pass
(`formulaWorkImpl`); from the second on, by `workOf` from the shared
`rowExps n φ`, computed at most once (`tryPivots_eq_tryPivotsWith`). `first`
holds until a linear pivot has been estimated. -/
def tryPivotsWith (n : Nat) (fits : Formula → Bool) (φ : Formula) (ks : Thunk (List (Nat × Nat))) :
    Bool → Nat → List ListPoly → Option Formula
  | _, _, [] => none
  | first, cap, p :: ps =>
    match linear? n p with
    | some (b, c) =>
      let w := if first then formulaWorkImpl n cap b c φ else workOf cap b c ks.get
      if w ≤ cap then
        let ψ := substFormula n b c φ
        if fits ψ then some ψ else tryPivotsWith n fits φ ks false (cap - w) ps
      else tryPivotsWith n fits φ ks false cap ps
    | none => tryPivotsWith n fits φ ks first cap ps

theorem tryPivots_eq_tryPivotsWith (n : Nat) (fits : Formula → Bool) (φ : Formula) :
    ∀ (first : Bool) (cap : Nat) (ps : List ListPoly),
      tryPivots n fits φ cap ps =
        tryPivotsWith n fits φ (Thunk.mk fun _ => rowExps n φ) first cap ps
  | _, _, [] => rfl
  | first, cap, p :: ps => by
    simp only [tryPivots, tryPivotsWith, Thunk.get]
    cases linear? n p with
    | none => exact tryPivots_eq_tryPivotsWith n fits φ _ _ ps
    | some bc =>
      have hw : (if first then formulaWorkImpl n cap bc.1 bc.2 φ
          else workOf cap bc.1 bc.2 (rowExps n φ)) = formulaWork n cap bc.1 bc.2 φ := by
        cases first
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (formulaWork_eq_workOf _ _ _ _ _).symm
        · simp only [↓reduceIte]
          rw [formulaWork_eq_formulaWorkImpl]
      simp only [hw]
      by_cases hw' : formulaWork n cap bc.1 bc.2 φ ≤ cap
      · by_cases hf : fits (substFormula n bc.1 bc.2 φ) = true
        · simp only [hw', hf, ↓reduceIte]
        · simp only [hw', hf, ↓reduceIte]
          exact tryPivots_eq_tryPivotsWith n fits φ _ _ ps
      · simp only [hw', ↓reduceIte]
        exact tryPivots_eq_tryPivotsWith n fits φ _ _ ps

/-- `tryPivots` through `tryPivotsWith`. -/
def tryPivotsImpl (n : Nat) (fits : Formula → Bool) (φ : Formula) (cap : Nat)
    (ps : List ListPoly) : Option Formula :=
  tryPivotsWith n fits φ (Thunk.mk fun _ => rowExps n φ) true cap ps

@[csimp] theorem tryPivots_eq_tryPivotsImpl : @tryPivots = @tryPivotsImpl := by
  funext n fits φ cap ps
  exact tryPivots_eq_tryPivotsWith n fits φ true cap ps

/-- Gauss elimination of the coordinate `n` from `φ`, by the first top-level
equation that is a pivot within the work `cap` and whose result `fits`. -/
def eliminate? (n cap : Nat) (fits : Formula → Bool) (φ : Formula) : Option Formula :=
  tryPivots n fits φ cap (equations false φ)

/-- Eliminate `∃` of the coordinates `m - 1, m - 2, …, m - sel.length` of `φ`,
innermost first. Step `i` substitutes the root of the pivot at index `sel[i]`
among the equations of the formula left by the steps before it, which need not
be simplified in between. Each step substitutes by `substKeep`, so the
eliminated coordinates remain in the exponent vectors of atoms free of them,
for the caller to `truncate`. There is no work guard: the caller computes the
result outside the kernel first. -/
def batch : Nat → List Nat → Formula → Option Formula
  | _, [], φ => some φ
  | m + 1, i :: is, φ =>
    match linear? m ((equations false φ).getD i []) with
    | some (b, c) => batch m is (substKeep m b c φ)
    | none => none
  | 0, _ :: _, _ => none

end Gauss

end Hex.VirtualSubst
