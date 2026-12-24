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

/-- `equations b φ` prepended to `acc`, visiting each node once. -/
def equationsOnto : Bool → Formula → List ListPoly → List ListPoly
  | false, .atom p .eq, acc => p :: acc
  | true, .atom p .ne, acc => p :: acc
  | b, .not φ, acc => equationsOnto (!b) φ acc
  | false, .and p q, acc => equationsOnto false p (equationsOnto false q acc)
  | true, .or p q, acc => equationsOnto true p (equationsOnto true q acc)
  | _, _, acc => acc

/-- `equationsOnto` over the pending subformulas `todo`, last pushed first, at constant
native stack (`equationsGo_cons`). -/
def equationsGo : List (Bool × Formula) → List ListPoly → List ListPoly
  | [], acc => acc
  | (false, .atom p .eq) :: todo, acc => equationsGo todo (p :: acc)
  | (true, .atom p .ne) :: todo, acc => equationsGo todo (p :: acc)
  | (b, .not φ) :: todo, acc => equationsGo ((!b, φ) :: todo) acc
  | (false, .and p q) :: todo, acc => equationsGo ((false, q) :: (false, p) :: todo) acc
  | (true, .or p q) :: todo, acc => equationsGo ((true, q) :: (true, p) :: todo) acc
  | _ :: todo, acc => equationsGo todo acc
termination_by todo => (todo.map fun e => sizeOf e.2).sum
decreasing_by
  all_goals (simp_wf; (try simp only [List.map_cons, List.sum_cons]); try omega)
  exact Nat.lt_add_of_pos_left (Formula.sizeOf_pos _)

/-- `equationsGo` on `(b, φ) :: todo` collects the equations of `φ` onto `acc` by
`equationsOnto`, then continues with `todo`. -/
theorem equationsGo_cons :
    ∀ (b : Bool) (φ : Formula) (todo : List (Bool × Formula)) (acc : List ListPoly),
      equationsGo ((b, φ) :: todo) acc = equationsGo todo (equationsOnto b φ acc)
  | b, .atom p c, todo, acc => by cases b <;> cases c <;> simp [equationsGo, equationsOnto]
  | b, .tt, todo, acc => by cases b <;> simp [equationsGo, equationsOnto]
  | b, .ff, todo, acc => by cases b <;> simp [equationsGo, equationsOnto]
  | b, .not φ, todo, acc => by
    rw [equationsGo, equationsGo_cons (!b) φ]; cases b <;> rfl
  | false, .and p q, todo, acc => by
    rw [equationsGo, equationsGo_cons false q, equationsGo_cons false p]; rfl
  | true, .and p q, todo, acc => by simp [equationsGo, equationsOnto]
  | false, .or p q, todo, acc => by simp [equationsGo, equationsOnto]
  | true, .or p q, todo, acc => by
    rw [equationsGo, equationsGo_cons true q, equationsGo_cons true p]; rfl
  | b, .iff p q, todo, acc => by cases b <;> simp [equationsGo, equationsOnto]

/-- `equationsOnto`, recursing natively through at most `k` pending right operands and
running `equationsGo` below them (`equationsCut_eq`); left operands and negations are tail
calls and keep `k`. -/
def equationsCut : Nat → Bool → @& Formula → List ListPoly → List ListPoly
  | 0, b, φ, acc => equationsGo [(b, φ)] acc
  | _ + 1, false, .atom p .eq, acc => p :: acc
  | _ + 1, true, .atom p .ne, acc => p :: acc
  | k + 1, b, .not φ, acc => equationsCut (k + 1) (!b) φ acc
  | k + 1, false, .and p q, acc => equationsCut (k + 1) false p (equationsCut k false q acc)
  | k + 1, true, .or p q, acc => equationsCut (k + 1) true p (equationsCut k true q acc)
  | _ + 1, _, _, acc => acc

/-- For every cutoff `k`, both prepend the selected atom polynomials to `acc` in left-to-right
order. The traversal starts in negative polarity when `b` holds, flips polarity through
negation, follows conjunctions in positive polarity and disjunctions in negative polarity, and
selects equations in positive polarity and disequalities in negative polarity. -/
theorem equationsCut_eq :
    ∀ (k : Nat) (b : Bool) (φ : Formula) (acc : List ListPoly),
      equationsCut k b φ acc = equationsOnto b φ acc
  | 0, b, φ, acc => by rw [equationsCut, equationsGo_cons, equationsGo]
  | k + 1, false, .atom p c, acc => by cases c <;> rfl
  | k + 1, true, .atom p c, acc => by cases c <;> rfl
  | k + 1, b, .tt, acc => by cases b <;> rfl
  | k + 1, b, .ff, acc => by cases b <;> rfl
  | k + 1, b, .not φ, acc => by
    rw [equationsCut, equationsCut_eq (k + 1) (!b) φ]; cases b <;> rfl
  | k + 1, false, .and p q, acc => by
    rw [equationsCut, equationsCut_eq k false q, equationsCut_eq (k + 1) false p]; rfl
  | k + 1, true, .and p q, acc => rfl
  | k + 1, false, .or p q, acc => rfl
  | k + 1, true, .or p q, acc => by
    rw [equationsCut, equationsCut_eq k true q, equationsCut_eq (k + 1) true p]; rfl
  | k + 1, b, .iff p q, acc => by cases b <;> rfl

/-- `equationsOnto` at bounded native stack (`equationsOnto_eq_equationsOntoImpl`). -/
@[inline] def equationsOntoImpl (b : Bool) (φ : Formula) (acc : List ListPoly) :
    List ListPoly :=
  equationsCut 64 b φ acc

/-- Both prepend the selected atom polynomials to `acc` in left-to-right order. The traversal
starts in negative polarity when `b` holds, flips polarity through negation, follows
conjunctions in positive polarity and disjunctions in negative polarity, and selects equations
in positive polarity and disequalities in negative polarity. -/
@[csimp] theorem equationsOnto_eq_equationsOntoImpl : @equationsOnto = @equationsOntoImpl := by
  funext b φ acc; exact (equationsCut_eq 64 b φ acc).symm

/-- The polynomials `p` with `p = 0` a top-level conjunct of `φ`, or of `¬ φ`
when `b` holds, in time linear in the formula. Its equations by constructor
are `equations_atom`, `equations_not`, `equations_and`, `equations_or` and the
empty cases. -/
def equations (b : Bool) (φ : Formula) : List ListPoly := equationsOnto b φ []

/-- `equationsOnto b φ acc` lists the polynomials selected by `equations b φ`, followed by
`acc`. -/
theorem equationsOnto_eq (φ : Formula) :
    ∀ (b : Bool) (acc : List ListPoly), equationsOnto b φ acc = equations b φ ++ acc := by
  unfold equations
  induction φ with
  | atom p c => intro b acc; cases b <;> cases c <;> rfl
  | tt => intro b acc; cases b <;> rfl
  | ff => intro b acc; cases b <;> rfl
  | not φ ih => intro b acc; cases b <;> exact ih _ acc
  | and p q ihp ihq =>
    intro b acc
    cases b
    · show equationsOnto false p (equationsOnto false q acc) =
        equationsOnto false p (equationsOnto false q []) ++ acc
      rw [ihp false (equationsOnto false q acc), ihq false acc,
        ihp false (equationsOnto false q []), List.append_assoc]
    · rfl
  | or p q ihp ihq =>
    intro b acc
    cases b
    · rfl
    · show equationsOnto true p (equationsOnto true q acc) =
        equationsOnto true p (equationsOnto true q []) ++ acc
      rw [ihp true (equationsOnto true q acc), ihq true acc,
        ihp true (equationsOnto true q []), List.append_assoc]
  | iff p q => intro b acc; cases b <;> rfl

/-- The equations of `¬ φ` are those of `φ` in the opposite polarity. -/
theorem equations_not (b : Bool) (φ : Formula) : equations b (.not φ) = equations (!b) φ := by
  cases b <;> rfl

/-- In conjunctive position, the equations of `φ ∧ ψ` are those of `φ` followed by those of
`ψ`. -/
theorem equations_and (φ ψ : Formula) :
    equations false (.and φ ψ) = equations false φ ++ equations false ψ :=
  equationsOnto_eq φ false _

/-- In disjunctive position, the equations of `φ ∨ ψ` are those of `φ` followed by those of
`ψ`. -/
theorem equations_or (φ ψ : Formula) :
    equations true (.or φ ψ) = equations true φ ++ equations true ψ :=
  equationsOnto_eq φ true _

/-- No equation of a conjunction is collected in disjunctive position; `simp` uses it as a
definitional step, which leaves no constant in the proof term. -/
theorem equations_and_true (φ ψ : Formula) : equations true (.and φ ψ) = [] := rfl

/-- No equation of a disjunction is collected in conjunctive position; `simp` uses it as a
definitional step, which leaves no constant in the proof term. -/
theorem equations_or_false (φ ψ : Formula) : equations false (.or φ ψ) = [] := rfl

/-- `true` has no equations, in either polarity. -/
theorem equations_tt (b : Bool) : equations b .tt = [] := by cases b <;> rfl

/-- `false` has no equations, in either polarity. -/
theorem equations_ff (b : Bool) : equations b .ff = [] := by cases b <;> rfl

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
  | .iff p q =>
    mkIff (substFormula n b c p) (substFormula n b c q)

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
  | .iff p q =>
    mkIff (substKeep n b c p) (substKeep n b c q)

/-- Drop the exponent entries past the first `n` coordinates. -/
def truncate (n : Nat) : Formula → Formula
  | .atom p cmp => .atom (p.map fun t => (t.1.take n, t.2)) cmp
  | .tt => .tt
  | .ff => .ff
  | .not p => .not (truncate n p)
  | .and p q => .and (truncate n p) (truncate n q)
  | .or p q => .or (truncate n p) (truncate n q)
  | .iff p q => .iff (truncate n p) (truncate n q)

/-- `truncate n φ` is `Formula.rebuild` of `φ`, with each atom's exponent vectors cut to their
first `n` entries and the connectives kept. -/
theorem truncate_eq_rebuild (n : Nat) (φ : Formula) :
    truncate n φ =
      Formula.rebuild (fun p c => .atom (p.map fun t => (t.1.take n, t.2)) c)
        .tt .ff .not .and .or .iff φ := by
  induction φ <;> simp only [truncate, Formula.rebuild, *]

/-- `truncate`, recursing natively to depth `k` and rebuilding the subformulas below it with
`Formula.rebuildGo` (`truncateCut_eq`). -/
def truncateCut (n : Nat) : Nat → @& Formula → Formula
  | 0, φ =>
    Formula.rebuildGo (fun p c => .atom (p.map fun t => (t.1.take n, t.2)) c)
      .tt .ff .not .and .or .iff .tt [.visit φ] []
  | _ + 1, .atom p c => .atom (p.map fun t => (t.1.take n, t.2)) c
  | _ + 1, .tt => .tt
  | _ + 1, .ff => .ff
  | k + 1, .not p => .not (truncateCut n k p)
  | k + 1, .and p q => .and (truncateCut n k p) (truncateCut n k q)
  | k + 1, .or p q => .or (truncateCut n k p) (truncateCut n k q)
  | k + 1, .iff p q => .iff (truncateCut n k p) (truncateCut n k q)

/-- For every depth `k`, `truncateCut n k φ` and `truncate n φ` both cut each exponent vector of
`φ` to its first `n` entries and keep the connectives. -/
theorem truncateCut_eq (n : Nat) : ∀ (k : Nat) (φ : Formula), truncateCut n k φ = truncate n φ
  | 0, φ => by rw [truncateCut, Formula.rebuildGo_single, truncate_eq_rebuild]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => by simp only [truncateCut, truncate]
  | k + 1, .not p => by simp only [truncateCut, truncate, truncateCut_eq n k p]
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => by
    simp only [truncateCut, truncate, truncateCut_eq n k p, truncateCut_eq n k q]

/-- `truncate` at bounded native stack (`truncate_eq_truncateImpl`). -/
@[inline] def truncateImpl (n : Nat) (φ : Formula) : Formula := truncateCut n 64 φ

/-- `truncate n φ` and `truncateImpl n φ` both cut each exponent vector of `φ` to its first `n`
entries and keep the connectives; `truncateImpl` does so at bounded native stack. -/
@[csimp] theorem truncate_eq_truncateImpl : @truncate = @truncateImpl := by
  funext n φ; exact (truncateCut_eq n 64 φ).symm

/-! # Shared powers

Compiled code substitutes through a table of the powers of `-c` that the rows
ask for, built once per pivot: each requested exponent, and each exponent its
repeated squaring passes through, is computed once and shared across rows and
atoms. The table is a binary trie of exponents (`PowTrie`), so a lookup of `c ^ k`
walks the `log k` steps its squaring takes, without hashing or comparing
exponents. `-c` itself is computed only if some atom contains `x`. -/

/-- `npow n c f k` and `npow n c f' k` agree whenever `k` is less than both `2 ^ f` and
`2 ^ f'`. -/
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

/-- If `T` is correct as the node of `p` and the default `d ()` is `c ^ p`, then `val d T` is
`c ^ p`. -/
theorem val_eq {n : Nat} {c : ListPoly} {d : Unit → ListPoly} {T : PowTrie} {p : Nat}
    (hT : Good n c T p) (hd : d () = npow n c p p) : val d T = npow n c p p := by
  cases T with
  | nil => exact hd
  | node v z o => exact hT.1

/-- If `T` is correct as the node of `p` and `d ()` is `c ^ p`, then `fill d T` is a nonempty
table correct as the node of `p`. -/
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

/-- `walkVal` returns the same polynomial component as `walk` for every input table. -/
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

/-- If `q >>> i` is nonzero and `T` is nonempty and correct at that index, then `walk n c q T i`
returns `c ^ q` and a nonempty table still correct at `q >>> i`. -/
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

/-- The root table is correct as the node of `1`. -/
theorem root_good (n : Nat) (c : ListPoly) : Good n c (root n c) 1 :=
  ⟨by simp [npow], trivial, trivial⟩

/-- Shifting a nonzero `q` right by `q.log2` leaves `1`. -/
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

/-- On a table of powers of `c`, `pow n c T q` is `c ^ q`. -/
theorem pow_eq {n : Nat} {c : ListPoly} {T : PowTrie} (hT : Table n c T) (q : Nat) :
    pow n c T q = npow n c q q := by
  unfold pow
  split
  · subst_vars; simp [npow]
  · rename_i hq
    have h1 := shiftRight_log2 hq
    rw [walkVal_eq]
    exact (walk_spec n c q _ T (by rw [h1]; omega) hT.1 (by rw [h1]; exact hT.2)).1

/-- Inserting an exponent into a table of powers of `c` gives a table of powers of `c`. -/
theorem insert_table {n : Nat} {c : ListPoly} {T : PowTrie} (hT : Table n c T) (q : Nat) :
    Table n c (insert n c T q) := by
  unfold insert
  split
  · exact hT
  · rename_i hq
    have h1 := shiftRight_log2 hq
    obtain ⟨_, h2, h3⟩ := walk_spec n c q _ T (by rw [h1]; omega) hT.1 (by rw [h1]; exact hT.2)
    exact ⟨h2, by rw [← h1]; exact h3⟩

/-- Inserting the exponents `lastExp m t.1` of the terms `t` of `ts`, one after another, into a
table of powers of `c` gives a table of powers of `c`. -/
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
  | .and p q, a | .or p q, a | .iff p q, a =>
    let a := xTerms n p a
    if 2 ≤ a then a else xTerms n q a

/-- `xTerms` over the formulas `todo` in order, stopping once the count reaches two after a
leaf, at constant native stack (`xTermsGo_cons`). -/
def xTermsGo (n : Nat) : List Formula → Nat → Nat
  | [], a => a
  | .atom p _ :: todo, a =>
    let a := p.foldl (fun a t => if lastExp n t.1 = 0 then a else a + 1) a
    if 2 ≤ a then a else xTermsGo n todo a
  | .tt :: todo, a | .ff :: todo, a => if 2 ≤ a then a else xTermsGo n todo a
  | .not p :: todo, a => xTermsGo n (p :: todo) a
  | .and p q :: todo, a | .or p q :: todo, a | .iff p q :: todo, a =>
    xTermsGo n (p :: q :: todo) a
termination_by todo => (todo.map sizeOf).sum
decreasing_by
  all_goals simp_wf
  all_goals try simp
  all_goals first | omega | exact Formula.sizeOf_pos _

/-- On `φ :: todo`, `xTermsGo n` starts at `a` and counts stored terms with positive exponent at
coordinate `n` by `xTerms n φ a`. It returns that count if it is at least two and otherwise
continues with `todo` from that count. -/
theorem xTermsGo_cons (n : Nat) : ∀ (φ : Formula) (todo : List Formula) (a : Nat),
    xTermsGo n (φ :: todo) a =
      if 2 ≤ xTerms n φ a then xTerms n φ a else xTermsGo n todo (xTerms n φ a)
  | .atom _ _, _, _ | .tt, _, _ | .ff, _, _ => by rw [xTermsGo]; rfl
  | .not p, todo, a => by rw [xTermsGo, xTermsGo_cons n p]; rfl
  | .and p q, todo, a | .or p q, todo, a | .iff p q, todo, a => by
    rw [xTermsGo, xTermsGo_cons n p, xTermsGo_cons n q]
    simp only [xTerms]
    split <;> simp [*]

/-- `xTerms`, recursing natively with at most `k` calls pending, tail calls not counted, and
handing the subformulas beyond that to `xTermsGo` (`xTermsCut_eq`). -/
def xTermsCut (n : Nat) : Nat → @& Formula → Nat → Nat
  | 0, φ, a => xTermsGo n [φ] a
  | _ + 1, .atom p _, a => p.foldl (fun a t => if lastExp n t.1 = 0 then a else a + 1) a
  | _ + 1, .tt, a | _ + 1, .ff, a => a
  | k + 1, .not p, a => xTermsCut n (k + 1) p a
  | k + 1, .and p q, a | k + 1, .or p q, a | k + 1, .iff p q, a =>
    let a := xTermsCut n k p a; if 2 ≤ a then a else xTermsCut n (k + 1) q a

/-- For every cutoff `k`, starting from `a`, both visit leaves from left to right, add the number
of stored terms with nonzero exponent at coordinate `n` for each atom they visit, and stop after a
leaf if the count is at least two. -/
theorem xTermsCut_eq (n : Nat) : ∀ (k : Nat) (φ : Formula) (a : Nat),
    xTermsCut n k φ a = xTerms n φ a
  | 0, φ, a => by rw [xTermsCut, xTermsGo_cons, xTermsGo]; split <;> rfl
  | _ + 1, .atom _ _, _ | _ + 1, .tt, _ | _ + 1, .ff, _ => by simp only [xTermsCut, xTerms]
  | k + 1, .not p, a => by rw [xTermsCut, xTermsCut_eq n (k + 1) p, xTerms]
  | k + 1, .and p q, a | k + 1, .or p q, a | k + 1, .iff p q, a => by
    simp only [xTermsCut, xTerms, xTermsCut_eq n k p, xTermsCut_eq n (k + 1) q]

/-- `xTerms` at bounded native stack (`xTerms_eq_xTermsImpl`). -/
@[inline] def xTermsImpl (n : Nat) (φ : Formula) (a : Nat) : Nat := xTermsCut n 64 φ a

/-- Starting from `a`, both visit leaves from left to right, add the number of stored terms with
nonzero exponent at coordinate `n` for each atom they visit, and stop after a leaf if the count is
at least two. -/
@[csimp] theorem xTerms_eq_xTermsImpl : @xTerms = @xTermsImpl := by
  funext n φ a; exact (xTermsCut_eq n 64 φ a).symm

/-- Whether at least two terms of `φ` contain `x`, so that a table of powers can be
shared. -/
def shares (n : Nat) (φ : Formula) : Bool := 2 ≤ xTerms n φ 0

/-- The table of the powers of `nc` that substituting `x := -c/b` into the
polynomials `ps` asks for, with `nc = -c`: the exponents of `x` in those of `ps`
that contain it. `nc` is forced only at the first such polynomial. -/
def tableOf (n : Nat) (nc : Thunk ListPoly) (ps : List ListPoly) : PowTrie :=
  ps.foldl (fun T p =>
    if lastDegree n p = 0 then T
    else
      p.foldl (fun T t => PowTrie.insert n nc.get T (lastExp n t.1)) (PowTrie.orRoot n nc.get T))
    .nil

/-- The table of the powers of `nc` that `substFormula n b c φ` asks for. -/
def powTable (n : Nat) (nc : Thunk ListPoly) (φ : Formula) : PowTrie :=
  tableOf n nc (Formula.polys φ)

/-- A table of powers of `c`, or the empty table, which holds nothing. -/
def PowTable (n : Nat) (c : ListPoly) (T : PowTrie) : Prop := T = .nil ∨ PowTrie.Table n c T

/-- `tableOf n nc ps` is empty or a table of powers of `nc.get`. -/
theorem tableOf_spec (n : Nat) (nc : Thunk ListPoly) (ps : List ListPoly) :
    PowTable n nc.get (tableOf n nc ps) := by
  unfold tableOf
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

/-- `powTable n nc φ` is empty or a table of powers of `nc.get`. -/
theorem powTable_spec (n : Nat) (nc : Thunk ListPoly) (φ : Formula) :
    PowTable n nc.get (powTable n nc φ) :=
  tableOf_spec n nc _

/-- `row`, reading the power of `nc` from `T`. -/
def rowWith (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) (e : Nat)
    (t : MvPoly.Kernel.Term Int) : ListPoly :=
  let k := lastExp n t.1
  mul (mono (t.1.take n) (t.2 * ipow b (e - k)))
    (match T with
     | .nil => npow n nc.get k k
     | T => PowTrie.pow n nc.get T k)

/-- Given an empty table or a correct table of powers of `nc.get`, both rows multiply the
monomial formed from the first `n` exponents of `t`, with coefficient `t.2 * b^(e - k)`, by the
`k`-th power of `nc.get`, where `k` is the exponent at coordinate `n` and `e - k` is truncated at
zero. -/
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

/-- Given a table of powers of `-c`, or the empty table, `substWithTable` at `negThunk c` is
`substWith n b c (scale n p) p`. -/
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
  | .iff p q =>
    mkIff (substFormulaWith n b nc T p) (substFormulaWith n b nc T q)

/-- `substKeep`, given `nc` evaluating to `-c` and a table of its powers. -/
def substKeepWith (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) :
    Formula → Formula
  | .atom p cmp => mkAtom (if lastDegree n p = 0 then p else substWithTable n b nc T p) cmp
  | .tt => .tt
  | .ff => .ff
  | .not p => mkNot (substKeepWith n b nc T p)
  | .and p q => mkAnd (substKeepWith n b nc T p) (substKeepWith n b nc T q)
  | .or p q => mkOr (substKeepWith n b nc T p) (substKeepWith n b nc T q)
  | .iff p q =>
    mkIff (substKeepWith n b nc T p) (substKeepWith n b nc T q)

/-- The atom of `substFormulaWith`. -/
def substAtom (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) (p : ListPoly)
    (cmp : Cmp) : Formula :=
  mkAtom (if lastDegree n p = 0 then
    MvPoly.Kernel.normalize (p.map fun t => (t.1.take n, t.2))
    else substWithTable n b nc T p) cmp

/-- `substFormulaWith n b nc T φ` is `Formula.rebuild` of `φ`, with atoms mapped by `substAtom`
and the connectives by `mkNot`, `mkAnd`, `mkOr` and `mkIff`. -/
theorem substFormulaWith_eq_rebuild (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie)
    (φ : Formula) :
    substFormulaWith n b nc T φ =
      Formula.rebuild (substAtom n b nc T) .tt .ff mkNot mkAnd mkOr mkIff φ := by
  induction φ <;> simp only [substFormulaWith, Formula.rebuild, substAtom, *]

/-- `substFormulaWith`, recursing natively to depth `k` and rebuilding the subformulas below it with
`Formula.rebuildGo` (`substFormulaCut_eq`). -/
def substFormulaCut (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) :
    Nat → @& Formula → Formula
  | 0, φ => Formula.rebuildGo (substAtom n b nc T) .tt .ff mkNot mkAnd mkOr mkIff .tt [.visit φ] []
  | _ + 1, .atom p c => substAtom n b nc T p c
  | _ + 1, .tt => .tt
  | _ + 1, .ff => .ff
  | k + 1, .not p => mkNot (substFormulaCut n b nc T k p)
  | k + 1, .and p q => mkAnd (substFormulaCut n b nc T k p) (substFormulaCut n b nc T k q)
  | k + 1, .or p q => mkOr (substFormulaCut n b nc T k p) (substFormulaCut n b nc T k q)
  | k + 1, .iff p q =>
    mkIff (substFormulaCut n b nc T k p) (substFormulaCut n b nc T k q)

/-- For every depth cutoff, both rebuild the formula with constant folding. For an atom polynomial
`p` with any stored term whose exponent at coordinate `n` is positive, both sum the rows of every
term of `p`, each the product of the monomial with the term's first `n` exponents and its
coefficient times `b ^ (scale n p - k)`, and the polynomial returned for exponent `k` by the power
lookup, where `k` is the term's exponent at coordinate `n`. An empty table computes the powers
directly. When every stored exponent of `p` at `n` is zero, both truncate the exponent vectors to
their first `n` entries and normalize. -/
theorem substFormulaCut_eq (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) :
    ∀ (k : Nat) (φ : Formula), substFormulaCut n b nc T k φ = substFormulaWith n b nc T φ
  | 0, φ => by rw [substFormulaCut, Formula.rebuildGo_single, substFormulaWith_eq_rebuild]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => by
    simp only [substFormulaCut, substFormulaWith, substAtom]
  | k + 1, .not p => by
    simp only [substFormulaCut, substFormulaWith, substFormulaCut_eq n b nc T k p]
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => by
    simp only [substFormulaCut, substFormulaWith, substFormulaCut_eq n b nc T k p,
      substFormulaCut_eq n b nc T k q]

/-- `substFormulaWith` at bounded native stack (`substFormulaWith_eq_substFormulaWithImpl`). -/
@[inline] def substFormulaWithImpl (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie)
    (φ : Formula) : Formula :=
  substFormulaCut n b nc T 64 φ

/-- Both rebuild the formula with constant folding. For an atom polynomial `p` with any stored term
whose exponent at coordinate `n` is positive, both sum the rows of every term of `p`, each the
product of the monomial with the term's first `n` exponents and its coefficient times
`b ^ (scale n p - k)`, and the polynomial returned for exponent `k` by the power lookup, where `k`
is the term's exponent at coordinate `n`. An empty table computes the powers directly. When every
stored exponent of `p` at `n` is zero, both truncate the exponent vectors to their first `n`
entries and normalize. -/
@[csimp] theorem substFormulaWith_eq_substFormulaWithImpl :
    @substFormulaWith = @substFormulaWithImpl := by
  funext n b nc T φ; exact (substFormulaCut_eq n b nc T 64 φ).symm

/-- The atom of `substKeepWith`. -/
def keepAtom (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) (p : ListPoly)
    (cmp : Cmp) : Formula :=
  mkAtom (if lastDegree n p = 0 then p else substWithTable n b nc T p) cmp

/-- `substKeepWith n b nc T φ` is `Formula.rebuild` of `φ`, with atoms mapped by `keepAtom` and
the connectives by `mkNot`, `mkAnd`, `mkOr` and `mkIff`. -/
theorem substKeepWith_eq_rebuild (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie)
    (φ : Formula) :
    substKeepWith n b nc T φ = Formula.rebuild (keepAtom n b nc T) .tt .ff mkNot mkAnd mkOr mkIff φ := by
  induction φ <;> simp only [substKeepWith, Formula.rebuild, keepAtom, *]

/-- `substKeepWith`, recursing natively to depth `k` and rebuilding the subformulas below it with
`Formula.rebuildGo` (`substKeepCut_eq`). -/
def substKeepCut (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) :
    Nat → @& Formula → Formula
  | 0, φ => Formula.rebuildGo (keepAtom n b nc T) .tt .ff mkNot mkAnd mkOr mkIff .tt [.visit φ] []
  | _ + 1, .atom p c => keepAtom n b nc T p c
  | _ + 1, .tt => .tt
  | _ + 1, .ff => .ff
  | k + 1, .not p => mkNot (substKeepCut n b nc T k p)
  | k + 1, .and p q => mkAnd (substKeepCut n b nc T k p) (substKeepCut n b nc T k q)
  | k + 1, .or p q => mkOr (substKeepCut n b nc T k p) (substKeepCut n b nc T k q)
  | k + 1, .iff p q =>
    mkIff (substKeepCut n b nc T k p) (substKeepCut n b nc T k q)

/-- For every depth cutoff, both rebuild the formula with constant folding. For an atom polynomial
`p` with any stored term whose exponent at coordinate `n` is positive, both sum the rows of every
term of `p`, each the product of the monomial with the term's first `n` exponents and its
coefficient times `b ^ (scale n p - k)`, and the polynomial returned for exponent `k` by the power
lookup, where `k` is the term's exponent at coordinate `n`. An empty table computes the powers
directly. When every stored exponent of `p` at `n` is zero, both pass `p` unchanged to
`mkAtom`. -/
theorem substKeepCut_eq (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) :
    ∀ (k : Nat) (φ : Formula), substKeepCut n b nc T k φ = substKeepWith n b nc T φ
  | 0, φ => by rw [substKeepCut, Formula.rebuildGo_single, substKeepWith_eq_rebuild]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => by
    simp only [substKeepCut, substKeepWith, keepAtom]
  | k + 1, .not p => by simp only [substKeepCut, substKeepWith, substKeepCut_eq n b nc T k p]
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => by
    simp only [substKeepCut, substKeepWith, substKeepCut_eq n b nc T k p,
      substKeepCut_eq n b nc T k q]

/-- `substKeepWith` at bounded native stack (`substKeepWith_eq_substKeepWithImpl`). -/
@[inline] def substKeepWithImpl (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie)
    (φ : Formula) : Formula :=
  substKeepCut n b nc T 64 φ

/-- Both rebuild the formula with constant folding. For an atom polynomial `p` with any stored term
whose exponent at coordinate `n` is positive, both sum the rows of every term of `p`, each the
product of the monomial with the term's first `n` exponents and its coefficient times
`b ^ (scale n p - k)`, and the polynomial returned for exponent `k` by the power lookup, where `k`
is the term's exponent at coordinate `n`. An empty table computes the powers directly. When every
stored exponent of `p` at `n` is zero, both pass `p` unchanged to `mkAtom`. -/
@[csimp] theorem substKeepWith_eq_substKeepWithImpl : @substKeepWith = @substKeepWithImpl := by
  funext n b nc T φ; exact (substKeepCut_eq n b nc T 64 φ).symm

/-- Given a table of powers of `-c`, or the empty table, `substFormulaWith` at `negThunk c` is
`substFormula n b c`. -/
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
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    simp only [substFormulaWith, substFormula, ihp, ihq]

/-- Given a table of powers of `-c`, or the empty table, `substKeepWith` at `negThunk c` is
`substKeep n b c`. -/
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
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    simp only [substKeepWith, substKeep, ihp, ihq]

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

/-- Both form the same scaled polynomial substitution. For an atom polynomial `p` with any stored
term whose exponent at coordinate `n` is positive, both sum the rows of every term of `p`: each
retains the term's first `n` exponents and multiplies its coefficient by `b ^ (scale n p - k)` and
its monomial by `(-c) ^ k`, where `k` is the term's exponent at coordinate `n`. When every stored
exponent of `p` at `n` is zero, both truncate the exponent vectors to their first `n` entries and
normalize. `substFormulaImpl` computes `-c` at most once and shares its powers when at least two
stored term occurrences have positive exponent at `n`. -/
@[csimp] theorem substFormula_eq_substFormulaImpl : @substFormula = @substFormulaImpl := by
  funext n b c φ
  unfold substFormulaImpl
  split
  · exact (substFormulaWith_eq (powTable_spec n (negThunk c) φ) φ).symm
  · exact (substFormulaWith_eq (c := c) (Or.inl rfl) φ).symm

/-- Both form the same scaled polynomial substitution. For an atom polynomial `p` with any stored
term whose exponent at coordinate `n` is positive, both sum the rows of every term of `p`: each
retains the term's first `n` exponents and multiplies its coefficient by `b ^ (scale n p - k)` and
its monomial by `(-c) ^ k`, where `k` is the term's exponent at coordinate `n`. When every stored
exponent of `p` at `n` is zero, both pass `p` unchanged to `mkAtom`. `substKeepImpl` computes `-c`
at most once and shares its powers when at least two stored term occurrences have positive
exponent at `n`. -/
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

/-- `capMul cap a b` is `min (a * b) (cap + 1)`. -/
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

/-- For `2 ≤ a`, `k` steps of `capPow.go` from `min (a ^ j) (cap + 1)` give
`min (a ^ (j + k)) (cap + 1)`. -/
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

/-- `capPow cap a k` is `min (a ^ k) (cap + 1)`. -/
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

/-- For `1 ≤ a` and `1 ≤ cap`, `capPowSq cap a k` is `some (a ^ k)` when `a ^ k ≤ cap`, and
`none` otherwise. -/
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

/-- `capPowShort cap a k` and `capPow cap a k` both return `min (a ^ k) (cap + 1)`. They return
`1` at exponent zero, return `a` for positive exponents when `a ≤ 1`, and use the same capped
multiplication loop otherwise. -/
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

/-- `capPow cap a k` and `capPowLarge cap a k` are both `min (a ^ k) (cap + 1)`, the latter by
repeated squaring for `2 ≤ a ≤ cap` and `0 < k ≤ cap.log2`. -/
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

/-- Both functions return `min (a ^ k) (cap + 1)`, with `capPowImpl` selecting `capPowShort` for
`k < 8` and `capPowLarge` otherwise. -/
@[csimp] theorem capPow_eq_capPowImpl : @capPow = @capPowImpl := by
  funext cap a k
  rw [capPowImpl]
  split
  · rw [capPowShort_eq]
  · rw [capPow_eq_capPowLarge]

/-- The number of 64-bit words of `v`, at least one. -/
noncomputable def words (v : Nat) : Nat := go v v 1
where
  /-- `acc` plus the number of divisions by `2^64` that bring `v` below `2^64`, taking at most
`fuel` steps. -/
  go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, v, acc => if v < 18446744073709551616 then acc else go fuel (v / 18446744073709551616) (acc + 1)

/-- The bit length of `v`. -/
noncomputable def bitLen (v : Nat) : Nat := go v v 0
where
  /-- `acc` plus the number of halvings that bring `v` to zero, taking at most `fuel` steps. -/
  go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, v, acc => if v = 0 then acc else go fuel (v / 2) (acc + 1)

/-- Halving `v` lowers its base-2 logarithm by one, truncated at zero. -/
theorem log2_div_two (v : Nat) : (v / 2).log2 = v.log2 - 1 := by
  rw [Nat.log2_def v]
  split
  · omega
  · rw [show v / 2 = 0 by omega, Nat.log2_zero]

/-- Dividing `v` by `2 ^ j` lowers its base-2 logarithm by `j`, truncated at zero. -/
theorem log2_div_pow (v j : Nat) : (v / 2 ^ j).log2 = v.log2 - j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, log2_div_two, ih]; omega

/-- With fuel `v ≤ fuel`, `words.go fuel v acc` is `acc + v.log2 / 64`. -/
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

/-- With fuel `v ≤ fuel`, `bitLen.go fuel v acc` is `acc` plus the bit length of `v`: `0` for
`v = 0`, and `v.log2 + 1` otherwise. -/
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

/-- `words v` and `wordsImpl v` are both the number of 64-bit words of `v`, at least one, which
`wordsImpl` computes as `v.log2 / 64 + 1`. -/
@[csimp] theorem words_eq_wordsImpl : @words = @wordsImpl := by
  funext v
  rw [words, words_go _ _ _ (Nat.le_refl v), wordsImpl, Nat.add_comm]

/-- `bitLen v` and `bitLenImpl v` are both the bit length of `v`, `0` for `v = 0` and
`v.log2 + 1` otherwise, which `bitLenImpl` reads from `Nat.log2`. -/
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

/-- For `acc ≤ C`, `satSum C f acc xs` is `min C (acc + (xs.map f).sum)`. -/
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

/-- Folding the saturating sum `min C (w + f x)` over `xs` from `0` gives
`min C (xs.map f).sum`. -/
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

/-- Both sum the estimated row cost of every stored term of every atom occurrence, using its
polynomial's scale and its exponent at coordinate `n`, and cap the sum at `cap + 1`. -/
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

/-- For `acc ≤ cap + 1`, `workFused n cap r acc ps` is the `satSum` from `acc` of `r` over the
pairs `(scale n p, lastExp n t.1)` of the terms `t` of the polynomials `p` of `ps`. -/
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

/-- Both functions give the same capped substitution-work estimate, with `formulaWorkImpl`
accumulating row costs directly over the collected atom polynomials. -/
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

/-- With `rowExps n φ` supplied to `tryPivotsWith`, both searches return the substitution from the
first linear pivot whose estimated work fits the remaining cap and whose result passes `fits`, or
`none` if no pivot qualifies. The result agrees for either value of `first`. -/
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

/-- Both searches return the first linear pivot's substitution that fits the remaining work
budget and passes `fits`, or `none` if no pivot qualifies. The implementation accumulates the
first estimate over the collected atom polynomials and reuses the row-exponent list for later
estimates. -/
@[csimp] theorem tryPivots_eq_tryPivotsImpl : @tryPivots = @tryPivotsImpl := by
  funext n fits φ cap ps
  exact tryPivots_eq_tryPivotsWith n fits φ true cap ps

/-- Whether a top-level equation of `φ` is a Gauss pivot for the coordinate `n`,
as `eliminate?` reads them, regardless of budget. -/
def hasPivot (n : Nat) (φ : Formula) : Bool :=
  (equations false φ).any fun p => (linear? n p).isSome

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
noncomputable def batch : Nat → List Nat → Formula → Option Formula
  | _, [], φ => some φ
  | m + 1, i :: is, φ =>
    match linear? m ((equations false φ).getD i []) with
    | some (b, c) => batch m is (substKeep m b c φ)
    | none => none
  | 0, _ :: _, _ => none

/-! # Compiled batch

Every step of `batch` visits every atom, and `substKeep` reads the degree of
each in the eliminated coordinate, walking each exponent vector to it, while an
atom free of the coordinate is kept as it is. The compiled batch (`Marked.batch`)
marks each atom a step builds, when another step follows, with a bound `top k p`
past the coordinates below `k` in which `p` has positive degree; `k` is the step's
coordinate, so the bound reads no exponent the later steps cannot. A later step
keeps an atom whose bound shows it free of the coordinate without reading it again;
each step still visits and rebuilds every formula node. It reads the pivot by a
traversal that stops at it, and builds the table of powers from the atoms it
substitutes into. -/

/-- One past the index of the last nonzero entry among the first `k` of `e`, or `0`
if there is none; it reads at most `k` entries. -/
def lastNZ : Nat → List Nat → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | k + 1, a :: e =>
    let d := lastNZ k e
    if d = 0 ∧ a = 0 then 0 else d + 1

/-- If entry `j < k` of `e` is nonzero, then `j < lastNZ k e`. -/
theorem lt_lastNZ : ∀ {k : Nat} {e : List Nat} {j : Nat}, lastExp j e ≠ 0 → j < k →
    j < lastNZ k e
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ + 1, [], j, h, _ => by simp [lastExp] at h
  | k + 1, a :: e, 0, h, _ => by
    simp only [lastExp, List.getD_cons_zero] at h
    simp only [lastNZ]
    split <;> omega
  | k + 1, a :: e, j + 1, h, hj => by
    have := lt_lastNZ (k := k) (e := e) (j := j) (by simpa [lastExp] using h) (by omega)
    simp only [lastNZ]
    split <;> omega

/-- `lastNZ k e` read from position `i` on, where `last` is the answer for the entries before
`i`. It is tail-recursive (`lastNZGo_eq`). -/
def lastNZGo : Nat → List Nat → Nat → Nat → Nat
  | 0, _, _, last => last
  | _ + 1, [], _, last => last
  | k + 1, a :: e, i, last => lastNZGo k e (i + 1) (if a = 0 then last else i + 1)

/-- `lastNZGo k e i last` is `last` when `lastNZ k e = 0`, and `i + lastNZ k e` otherwise. -/
theorem lastNZGo_eq : ∀ (k : Nat) (e : List Nat) (i last : Nat),
    lastNZGo k e i last = if lastNZ k e = 0 then last else i + lastNZ k e
  | 0, _, _, _ => by simp [lastNZGo, lastNZ]
  | _ + 1, [], _, _ => by simp [lastNZGo, lastNZ]
  | k + 1, a :: e, i, last => by
    rw [lastNZGo, lastNZGo_eq k e]
    simp only [lastNZ]
    by_cases ha : a = 0 <;> by_cases hd : lastNZ k e = 0 <;> simp [ha, hd] <;> omega

/-- `lastNZ` by the tail-recursive `lastNZGo` (`lastNZ_eq_lastNZImpl`). -/
@[inline] def lastNZImpl (k : Nat) (e : List Nat) : Nat := lastNZGo k e 0 0

/-- `lastNZ k e` and `lastNZImpl k e` are both one past the index of the last nonzero entry among
the first `k` entries of `e`, or `0` if there is none; `lastNZImpl` is tail-recursive. -/
@[csimp] theorem lastNZ_eq_lastNZImpl : @lastNZ = @lastNZImpl := by
  funext k e; rw [lastNZImpl, lastNZGo_eq]; split <;> simp_all

/-- A bound past the coordinates below `k` in which `p` has positive degree. -/
def top (k : Nat) (p : ListPoly) : Nat := p.foldr (fun t d => max (lastNZ k t.1) d) 0

/-- If `top k p ≤ j < k`, then `p` has degree zero in coordinate `j`. -/
theorem lastDegree_top {k : Nat} {p : ListPoly} {j : Nat} (h : top k p ≤ j) (hj : j < k) :
    lastDegree j p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [top, List.foldr_cons] at h
    have h1 : lastExp j t.1 = 0 := Decidable.byContradiction fun h' => by
      have := lt_lastNZ h' hj
      omega
    have h2 := ih (by simp only [top]; omega)
    simp only [lastDegree, List.foldr_cons] at h2 ⊢
    omega

/-- At least two terms of `ps` contain `x`. The count stops at the polynomial that
reaches two; the fold still passes over the rest of `ps`. -/
def manyX (n : Nat) (ps : List ListPoly) : Bool :=
  2 ≤ ps.foldl (fun a p =>
    if 2 ≤ a then a else p.foldl (fun a t => if lastExp n t.1 = 0 then a else a + 1) a) 0

/-- `L[i]`, or the index left over past `L`. -/
def atIndex (L : List ListPoly) (i : Nat) : Nat ⊕ ListPoly :=
  if h : i < L.length then .inr L[i] else .inl (i - L.length)

/-- Indexing `L ++ L'` returns the right injection of the entry when `i` falls in `L`, or looks
up the leftover index `i - L.length` in `L'`. -/
theorem atIndex_append (L L' : List ListPoly) (i : Nat) :
    atIndex (L ++ L') i = match atIndex L i with
      | .inr p => .inr p
      | .inl j => atIndex L' j := by
  unfold atIndex
  by_cases h : i < L.length
  · simp [h, List.getElem_append_left, Nat.lt_add_right]
  · simp only [h, dite_false, List.length_append]
    by_cases h' : i - L.length < L'.length
    · simp [h', List.getElem_append_right (Nat.le_of_not_lt h), show i < L.length + L'.length by omega]
    · simp [h', show ¬ i < L.length + L'.length by omega, Nat.sub_sub]

/-- Whether an atom with relation `c` is an equation of `equations b`. -/
def isEq : Bool → Cmp → Bool
  | false, .eq | true, .ne => true
  | _, _ => false

/-- The equations of the atom `p c` are `[p]` when `isEq b c`, and `[]` otherwise. -/
theorem equations_atom (b : Bool) (p : ListPoly) (c : Cmp) :
    equations b (.atom p c) = if isEq b c then [p] else [] := by
  cases b <;> cases c <;> rfl

/-- `atIndex` of the equations of the pending formulas `l`, in order, by a
tail-recursive traversal that stops at the equation. -/
def eqGo : List (Bool × Formula) → Nat → Nat ⊕ ListPoly
  | [], i => .inl i
  | (b, .atom p c) :: l, i =>
    if isEq b c then (if i = 0 then .inr p else eqGo l (i - 1)) else eqGo l i
  | (_, .tt) :: l, i | (_, .ff) :: l, i => eqGo l i
  | (b, .not φ) :: l, i => eqGo ((!b, φ) :: l) i
  | (b, .and φ ψ) :: l, i => if b then eqGo l i else eqGo ((false, φ) :: (false, ψ) :: l) i
  | (b, .or φ ψ) :: l, i => if b then eqGo ((true, φ) :: (true, ψ) :: l) i else eqGo l i
  | (_, .iff _ _) :: l, i => eqGo l i
termination_by l => (l.map fun x => sizeOf x.2).sum
decreasing_by all_goals (simp_wf; (try simp only [List.map_cons, List.sum_cons]); try omega)

/-- Indexing `p :: L` at zero returns `.inr p`, and any positive index `i` delegates to `L` at
`i - 1`. -/
theorem atIndex_cons (p : ListPoly) (L : List ListPoly) (i : Nat) :
    atIndex (p :: L) i = if i = 0 then .inr p else atIndex L (i - 1) := by
  unfold atIndex
  cases i with
  | zero => simp
  | succ i =>
    simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ,
      Nat.add_sub_cancel, Nat.add_sub_add_right, Nat.add_one_ne_zero, ↓reduceIte]

/-- `eqGo l i` is `atIndex` at `i` of the concatenated equations of the pending formulas `l`. -/
theorem eqGo_eq : ∀ (l : List (Bool × Formula)) (i : Nat),
    eqGo l i = atIndex (l.flatMap fun x => equations x.1 x.2) i
  | [], i => by simp [eqGo, atIndex]
  | (b, .atom p c) :: l, i => by
    rw [eqGo]
    simp only [List.flatMap_cons, equations_atom]
    by_cases h : isEq b c
    · simp only [h, ↓reduceIte, List.singleton_append, atIndex_cons]
      split
      · rfl
      · exact eqGo_eq l (i - 1)
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact eqGo_eq l i
  | (b, .tt) :: l, i => by rw [eqGo, eqGo_eq l i]; cases b <;> rfl
  | (b, .ff) :: l, i => by rw [eqGo, eqGo_eq l i]; cases b <;> rfl
  | (b, .not φ) :: l, i => by rw [eqGo, eqGo_eq ((!b, φ) :: l) i]; cases b <;> rfl
  | (b, .and φ ψ) :: l, i => by
    cases b
    · rw [eqGo]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eqGo_eq]
      simp [equations_and, List.append_assoc]
    · rw [eqGo]
      simp only [↓reduceIte]
      rw [eqGo_eq]
      simp [equations_and_true]
  | (b, .or φ ψ) :: l, i => by
    cases b
    · rw [eqGo]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eqGo_eq]
      simp [equations_or_false]
    · rw [eqGo]
      simp only [↓reduceIte]
      rw [eqGo_eq]
      simp [equations_or, List.append_assoc]
  | (b, .iff φ ψ) :: l, i => by rw [eqGo, eqGo_eq l i]; cases b <;> rfl
termination_by l => (l.map fun x => sizeOf x.2).sum
decreasing_by all_goals (simp_wf; (try simp only [List.map_cons, List.sum_cons]); try omega)

/-- `atIndex (equations b φ) i`, by a tail-recursive traversal that stops at the
equation. -/
def eqAt (b : Bool) (φ : Formula) (i : Nat) : Nat ⊕ ListPoly := eqGo [(b, φ)] i

/-- For the equation list `L = equations b φ`, a zero-based index `i` returns `.inr L[i]` when in
range and `.inl (i - L.length)` otherwise. -/
theorem eqAt_eq (φ : Formula) (b : Bool) (i : Nat) : eqAt b φ i = atIndex (equations b φ) i := by
  simp [eqAt, eqGo_eq]

/-- The polynomial found, or `[]`. -/
def pick : Nat ⊕ ListPoly → ListPoly
  | .inr p => p
  | .inl _ => []

/-- `pick (atIndex L i)` is `L.getD i []`. -/
theorem pick_atIndex (L : List ListPoly) (i : Nat) : pick (atIndex L i) = L.getD i [] := by
  unfold atIndex
  split
  · simp [pick, List.getD_eq_getElem?_getD, *]
  · simp [pick, List.getD_eq_getElem?_getD, *]

/-- A formula for the compiled batch, whose atoms may carry a bound past their
support: `atom p c (some d)` holds a nonconstant `p` of degree zero in every
coordinate from `d` on below the batch's remaining arity (`Good`). -/
inductive Marked where
  | atom (p : ListPoly) (c : Cmp) (d : Option Nat)
  | tt
  | ff
  | not (φ : Marked)
  | and (φ ψ : Marked)
  | or (φ ψ : Marked)
  | iff (φ ψ : Marked)

namespace Marked

/-- The formula, without the bounds. -/
def erase : Marked → Formula
  | .atom p c _ => .atom p c
  | .tt => .tt
  | .ff => .ff
  | .not φ => .not φ.erase
  | .and φ ψ => .and φ.erase ψ.erase
  | .or φ ψ => .or φ.erase ψ.erase
  | .iff φ ψ => .iff φ.erase ψ.erase

/-- `φ`, with no atom bounded. -/
def mark : Formula → Marked
  | .atom p c => .atom p c none
  | .tt => .tt
  | .ff => .ff
  | .not φ => .not (mark φ)
  | .and φ ψ => .and (mark φ) (mark ψ)
  | .or φ ψ => .or (mark φ) (mark ψ)
  | .iff φ ψ => .iff (mark φ) (mark ψ)

/-- Erasing the bounds of `mark φ` gives back `φ`. -/
theorem erase_mark (φ : Formula) : (mark φ).erase = φ := by
  induction φ <;> simp_all [mark, erase]

/-- Every bound is correct below the arity `k`. -/
def Good (k : Nat) : Marked → Prop
  | .atom p _ (some d) => constVal? p = none ∧ ∀ j, j < k → d ≤ j → lastDegree j p = 0
  | .atom _ _ none => True
  | .tt | .ff => True
  | .not φ => Good k φ
  | .and φ ψ | .or φ ψ | .iff φ ψ => Good k φ ∧ Good k ψ

/-- `mark φ` carries no bounds, so its bounds are correct below every arity. -/
theorem good_mark (k : Nat) (φ : Formula) : (mark φ).Good k := by
  induction φ <;> simp_all [mark, Good]

/-- Bounds correct below the arity `k` are correct below every `k' ≤ k`. -/
theorem Good.mono {k k' : Nat} (hk : k' ≤ k) {φ : Marked} (h : φ.Good k) : φ.Good k' := by
  induction φ with
  | atom p c d =>
    cases d with
    | none => trivial
    | some d => exact ⟨h.1, fun j hj hd => h.2 j (by omega) hd⟩
  | tt | ff => trivial
  | not φ ih => exact ih h
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ | iff φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩

/-- `mkAtom p c`, bounded by `top k p` when `k ≠ 0`, for a batch whose remaining
steps eliminate coordinates below `k`. -/
def atomOf (k : Nat) (p : ListPoly) (c : Cmp) : Marked :=
  match constVal? p with
  | some v => if evalCmp c v then .tt else .ff
  | none => .atom p c (if k = 0 then none else some (top k p))

/-- `mkNot`. -/
def negate : Marked → Marked
  | .tt => .ff
  | .ff => .tt
  | φ => .not φ

/-- `mkAnd`. -/
def conj (φ ψ : Marked) : Marked :=
  match φ, ψ with
  | .ff, _ => .ff
  | _, .ff => .ff
  | .tt, ψ => ψ
  | φ, .tt => φ
  | φ, ψ => .and φ ψ

/-- `mkOr`. -/
def disj (φ ψ : Marked) : Marked :=
  match φ, ψ with
  | .tt, _ => .tt
  | _, .tt => .tt
  | .ff, ψ => ψ
  | φ, .ff => φ
  | φ, ψ => .or φ ψ

/-- `mkIff`. -/
def bicond (φ ψ : Marked) : Marked :=
  match φ, ψ with
  | .tt, ψ => ψ
  | .ff, ψ => negate ψ
  | φ, .tt => φ
  | φ, .ff => negate φ
  | φ, ψ => .iff φ ψ

/-- Erasing the bound of `atomOf k p c` gives `mkAtom p c`. -/
theorem erase_atomOf (k : Nat) (p : ListPoly) (c : Cmp) : (atomOf k p c).erase = mkAtom p c := by
  unfold atomOf mkAtom
  cases constVal? p with
  | none => rfl
  | some v => dsimp only; split <;> rfl

/-- The bound of `atomOf k p c` is correct below `k`. -/
theorem good_atomOf (k : Nat) (p : ListPoly) (c : Cmp) : (atomOf k p c).Good k := by
  unfold atomOf
  cases h : constVal? p with
  | none =>
    dsimp only
    split
    · trivial
    · exact ⟨h, fun _ hj hd => lastDegree_top hd hj⟩
  | some v => dsimp only; split <;> trivial

/-- Erasing `φ.negate` gives `mkNot φ.erase`. -/
theorem erase_negate (φ : Marked) : φ.negate.erase = mkNot φ.erase := by
  cases φ <;> rfl

/-- Erasing `conj φ ψ` gives `mkAnd φ.erase ψ.erase`. -/
theorem erase_conj (φ ψ : Marked) : (conj φ ψ).erase = mkAnd φ.erase ψ.erase := by
  cases φ <;> cases ψ <;> rfl

/-- Erasing `disj φ ψ` gives `mkOr φ.erase ψ.erase`. -/
theorem erase_disj (φ ψ : Marked) : (disj φ ψ).erase = mkOr φ.erase ψ.erase := by
  cases φ <;> cases ψ <;> rfl

/-- Erasing `bicond φ ψ` gives `mkIff φ.erase ψ.erase`. -/
theorem erase_bicond (φ ψ : Marked) : (bicond φ ψ).erase = mkIff φ.erase ψ.erase := by
  cases φ <;> cases ψ <;> rfl

/-- If the bounds of `φ` are correct below `k`, so are those of `φ.negate`. -/
theorem good_negate {k : Nat} {φ : Marked} (h : φ.Good k) : φ.negate.Good k := by
  cases φ <;> simp_all [negate, Good]

/-- If the bounds of `φ` and `ψ` are correct below `k`, so are those of `bicond φ ψ`. -/
theorem good_bicond {k : Nat} {φ ψ : Marked} (h : φ.Good k) (h' : ψ.Good k) :
    (bicond φ ψ).Good k := by
  cases φ <;> cases ψ <;> simp_all [bicond, negate, Good]

/-- If the bounds of `φ` and `ψ` are correct below `k`, so are those of `conj φ ψ`. -/
theorem good_conj {k : Nat} {φ ψ : Marked} (h : φ.Good k) (h' : ψ.Good k) :
    (conj φ ψ).Good k := by
  cases φ <;> cases ψ <;> simp_all [conj, Good]

/-- If the bounds of `φ` and `ψ` are correct below `k`, so are those of `disj φ ψ`. -/
theorem good_disj {k : Nat} {φ ψ : Marked} (h : φ.Good k) (h' : ψ.Good k) :
    (disj φ ψ).Good k := by
  cases φ <;> cases ψ <;> simp_all [disj, Good]

/-- The polynomials of the atoms of `φ` that a step eliminating coordinate `n`
reads, prepended to `acc`. -/
def pending (n : Nat) : Marked → List ListPoly → List ListPoly
  | .atom p _ (some d), acc => if d ≤ n then acc else p :: acc
  | .atom p _ none, acc => p :: acc
  | .tt, acc | .ff, acc => acc
  | .not φ, acc => pending n φ acc
  | .and φ ψ, acc | .or φ ψ, acc | .iff φ ψ, acc => pending n φ (pending n ψ acc)

/-- `atIndex (equations b φ.erase) i`, by a traversal that stops at the equation.
Compiled code runs `eqAtCut`, which falls back to the tail-recursive `eqGo` below a fixed
depth (`eqAt_eq_eqAtImpl`). -/
def eqAt : Bool → Marked → Nat → Nat ⊕ ListPoly
  | false, .atom p .eq _, i => if i = 0 then .inr p else .inl (i - 1)
  | true, .atom p .ne _, i => if i = 0 then .inr p else .inl (i - 1)
  | b, .not φ, i => eqAt (!b) φ i
  | false, .and φ ψ, i =>
    match eqAt false φ i with
    | .inr p => .inr p
    | .inl j => eqAt false ψ j
  | true, .or φ ψ, i =>
    match eqAt true φ i with
    | .inr p => .inr p
    | .inl j => eqAt true ψ j
  | _, _, i => .inl i

/-- For the equation list `L = equations b φ.erase`, a zero-based index `i` returns `.inr L[i]`
when in range and `.inl (i - L.length)` otherwise. -/
theorem eqAt_eq (φ : Marked) :
    ∀ (b : Bool) (i : Nat), eqAt b φ i = atIndex (equations b φ.erase) i := by
  induction φ with
  | atom p c d =>
    intro b i
    cases b <;> cases c <;> simp [eqAt, erase, equations_atom, isEq, atIndex] <;> split <;>
      first | rfl | omega
  | tt | ff => intro b i; cases b <;> simp [eqAt, erase, equations_tt, equations_ff, atIndex]
  | not φ ih => intro b i; simp only [eqAt, erase, equations_not, ih]
  | and φ ψ ihφ ihψ =>
    intro b i
    cases b
    · simp only [eqAt, erase, equations_and, atIndex_append, ihφ, ihψ]
    · simp [eqAt, erase, equations_and_true, atIndex]
  | or φ ψ ihφ ihψ =>
    intro b i
    cases b
    · simp [eqAt, erase, equations_or_false, atIndex]
    · simp only [eqAt, erase, equations_or, atIndex_append, ihφ, ihψ]
  | iff φ ψ => intro b i; cases b <;> rfl

/-- `substKeepWith` on `φ.erase`, keeping the atoms whose bound shows them free of
coordinate `n` without reading them, and bounding the atoms it builds below `k`. -/
def step (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) (k : Nat) : Marked → Marked
  | .atom p c (some d) =>
    if d ≤ n then .atom p c (some d)
    else atomOf k (if lastDegree n p = 0 then p else substWithTable n b nc T p) c
  | .atom p c none => atomOf k (if lastDegree n p = 0 then p else substWithTable n b nc T p) c
  | .tt => .tt
  | .ff => .ff
  | .not φ => (step n b nc T k φ).negate
  | .and φ ψ => conj (step n b nc T k φ) (step n b nc T k ψ)
  | .or φ ψ => disj (step n b nc T k φ) (step n b nc T k ψ)
  | .iff φ ψ => bicond (step n b nc T k φ) (step n b nc T k ψ)

/-- For `k ≤ n`, a table of powers of `-c` or the empty table, and `φ` with bounds correct
below `n + 1`, `step` erases to `substKeep n b c φ.erase` and has bounds correct below `k`. -/
theorem step_eq {n : Nat} {b : Int} {c : ListPoly} {T : PowTrie} {k : Nat} (hk : k ≤ n)
    (hT : PowTable n (negThunk c).get T) :
    ∀ φ : Marked, φ.Good (n + 1) →
      (step n b (negThunk c) T k φ).erase = Gauss.substKeep n b c φ.erase ∧
        (step n b (negThunk c) T k φ).Good k := by
  have hatom : ∀ p cmp, (atomOf k (if lastDegree n p = 0 then p
      else substWithTable n b (negThunk c) T p) cmp).erase =
      Gauss.substKeep n b c (.atom p cmp) := by
    intro p cmp
    rw [erase_atomOf, substWithTable_eq hT]
    rfl
  intro φ
  induction φ with
  | atom p cmp d =>
    intro hφ
    cases d with
    | none => exact ⟨hatom p cmp, good_atomOf _ _ _⟩
    | some d =>
      simp only [step]
      by_cases hd : d ≤ n
      · simp only [hd, ↓reduceIte]
        refine ⟨?_, Good.mono (by omega) hφ⟩
        simp only [erase, Gauss.substKeep, hφ.2 n (by omega) hd, ↓reduceIte, mkAtom, hφ.1]
      · simp only [hd, ↓reduceIte]
        exact ⟨hatom p cmp, good_atomOf _ _ _⟩
  | tt | ff => intro _; exact ⟨rfl, trivial⟩
  | not φ ih =>
    intro hφ
    obtain ⟨h1, h2⟩ := ih hφ
    exact ⟨by simp only [step, erase_negate, h1, erase, Gauss.substKeep], good_negate h2⟩
  | and φ ψ ihφ ihψ =>
    intro hφ
    obtain ⟨h1, h2⟩ := ihφ hφ.1
    obtain ⟨h3, h4⟩ := ihψ hφ.2
    exact ⟨by simp only [step, erase_conj, h1, h3, erase, Gauss.substKeep], good_conj h2 h4⟩
  | or φ ψ ihφ ihψ =>
    intro hφ
    obtain ⟨h1, h2⟩ := ihφ hφ.1
    obtain ⟨h3, h4⟩ := ihψ hφ.2
    exact ⟨by simp only [step, erase_disj, h1, h3, erase, Gauss.substKeep], good_disj h2 h4⟩
  | iff φ ψ ihφ ihψ =>
    intro hφ
    obtain ⟨h1, h2⟩ := ihφ hφ.1
    obtain ⟨h3, h4⟩ := ihψ hφ.2
    exact ⟨by simp only [step, erase_bicond, h1, h3, erase, Gauss.substKeep], good_bicond h2 h4⟩

/-! ## Bounded native stack

Compiled code runs `mark`, `erase`, `pending`, `eqAt` and `step` with at most a fixed
number of native frames, through the twins below. -/

/-- `φ` folded bottom-up into `β`: atoms by `g`, `true` and `false` by `t` and `f`, and the
connectives by `onNot`, `onAnd` and `onOr`. -/
def rebuild {β : Type} (g : ListPoly → Cmp → Option Nat → β) (t f : β) (onNot : β → β)
    (onAnd onOr onIff : β → β → β) : Marked → β
  | .atom p c d => g p c d
  | .tt => t
  | .ff => f
  | .not φ => onNot (rebuild g t f onNot onAnd onOr onIff φ)
  | .and φ ψ => onAnd (rebuild g t f onNot onAnd onOr onIff φ) (rebuild g t f onNot onAnd onOr onIff ψ)
  | .or φ ψ => onOr (rebuild g t f onNot onAnd onOr onIff φ) (rebuild g t f onNot onAnd onOr onIff ψ)
  | .iff φ ψ =>
    onIff (rebuild g t f onNot onAnd onOr onIff φ) (rebuild g t f onNot onAnd onOr onIff ψ)

/-- Pending work of `rebuildGo`: a subformula to fold, or a connective to apply to the
folded children on top of the result list. -/
inductive Build where
  | visit (φ : Marked)
  | not
  | and
  | or
  | iff

/-- A bound on the steps `rebuildGo` takes for one pending item. -/
noncomputable def Build.cost : Build → Nat
  | .visit φ => 2 * sizeOf φ
  | _ => 1

/-- `rebuild` run over the pending work `todo` onto the results `rs`, at constant native
stack (`rebuildGo_visit`). `d` is returned if the results run out, which they do not for
work that starts as a single `.visit`. -/
def rebuildGo {β : Type} (g : ListPoly → Cmp → Option Nat → β) (t f : β) (onNot : β → β)
    (onAnd onOr onIff : β → β → β) (d : β) : List Build → List β → β
  | [], [] => d
  | [], r :: _ => r
  | .visit (.atom p c e) :: todo, rs => rebuildGo g t f onNot onAnd onOr onIff d todo (g p c e :: rs)
  | .visit .tt :: todo, rs => rebuildGo g t f onNot onAnd onOr onIff d todo (t :: rs)
  | .visit .ff :: todo, rs => rebuildGo g t f onNot onAnd onOr onIff d todo (f :: rs)
  | .visit (.not φ) :: todo, rs => rebuildGo g t f onNot onAnd onOr onIff d (.visit φ :: .not :: todo) rs
  | .visit (.and φ ψ) :: todo, rs =>
    rebuildGo g t f onNot onAnd onOr onIff d (.visit φ :: .visit ψ :: .and :: todo) rs
  | .visit (.or φ ψ) :: todo, rs =>
    rebuildGo g t f onNot onAnd onOr onIff d (.visit φ :: .visit ψ :: .or :: todo) rs
  | .visit (.iff φ ψ) :: todo, rs =>
    rebuildGo g t f onNot onAnd onOr onIff d (.visit φ :: .visit ψ :: .iff :: todo) rs
  | .not :: todo, [] => rebuildGo g t f onNot onAnd onOr onIff d todo []
  | .not :: todo, r :: rs => rebuildGo g t f onNot onAnd onOr onIff d todo (onNot r :: rs)
  | .and :: todo, [] => rebuildGo g t f onNot onAnd onOr onIff d todo []
  | .and :: todo, [r] => rebuildGo g t f onNot onAnd onOr onIff d todo [r]
  | .and :: todo, r :: s :: rs => rebuildGo g t f onNot onAnd onOr onIff d todo (onAnd s r :: rs)
  | .or :: todo, [] => rebuildGo g t f onNot onAnd onOr onIff d todo []
  | .or :: todo, [r] => rebuildGo g t f onNot onAnd onOr onIff d todo [r]
  | .or :: todo, r :: s :: rs => rebuildGo g t f onNot onAnd onOr onIff d todo (onOr s r :: rs)
  | .iff :: todo, [] => rebuildGo g t f onNot onAnd onOr onIff d todo []
  | .iff :: todo, [r] => rebuildGo g t f onNot onAnd onOr onIff d todo [r]
  | .iff :: todo, r :: s :: rs =>
    rebuildGo g t f onNot onAnd onOr onIff d todo (onIff s r :: rs)
termination_by todo => (todo.map Build.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals simp [Build.cost]
  all_goals omega

/-- With `.visit φ` first, `rebuildGo` pushes the value of `φ` under `rebuild` with the same
callbacks onto `rs` and continues with `todo`. -/
theorem rebuildGo_visit {β : Type} (g : ListPoly → Cmp → Option Nat → β) (t f : β)
    (onNot : β → β) (onAnd onOr onIff : β → β → β) (d : β) :
    ∀ (φ : Marked) (todo : List Build) (rs : List β),
      rebuildGo g t f onNot onAnd onOr onIff d (.visit φ :: todo) rs =
        rebuildGo g t f onNot onAnd onOr onIff d todo (rebuild g t f onNot onAnd onOr onIff φ :: rs)
  | .atom _ _ _, _, _ | .tt, _, _ | .ff, _, _ => by rw [rebuildGo]; rfl
  | .not φ, todo, rs => by
    rw [rebuildGo, rebuildGo_visit g t f onNot onAnd onOr onIff d φ, rebuildGo]; rfl
  | .and φ ψ, todo, rs => by
    rw [rebuildGo, rebuildGo_visit g t f onNot onAnd onOr onIff d φ,
      rebuildGo_visit g t f onNot onAnd onOr onIff d ψ, rebuildGo]; rfl
  | .or φ ψ, todo, rs => by
    rw [rebuildGo, rebuildGo_visit g t f onNot onAnd onOr onIff d φ,
      rebuildGo_visit g t f onNot onAnd onOr onIff d ψ, rebuildGo]; rfl
  | .iff φ ψ, todo, rs => by
    rw [rebuildGo, rebuildGo_visit g t f onNot onAnd onOr onIff d φ,
      rebuildGo_visit g t f onNot onAnd onOr onIff d ψ, rebuildGo]; rfl

/-- `rebuildGo` on the single task `.visit φ`, with no results, is `rebuild` of `φ`. -/
theorem rebuildGo_single {β : Type} (g : ListPoly → Cmp → Option Nat → β) (t f : β)
    (onNot : β → β) (onAnd onOr onIff : β → β → β) (d : β) (φ : Marked) :
    rebuildGo g t f onNot onAnd onOr onIff d [.visit φ] [] = rebuild g t f onNot onAnd onOr onIff φ := by
  rw [rebuildGo_visit, rebuildGo]

/-- `mark φ` is `Formula.rebuild` of `φ`, with each atom given no bound and the connectives
kept. -/
theorem mark_eq_rebuild (φ : Formula) :
    mark φ = Formula.rebuild (fun p c => .atom p c none) .tt .ff .not .and .or .iff φ := by
  induction φ <;> simp only [mark, Formula.rebuild, *]

/-- `mark`, recursing natively to depth `k` and rebuilding the subformulas below it with
`Formula.rebuildGo` (`markCut_eq`). -/
def markCut : Nat → @& Formula → Marked
  | 0, φ => Formula.rebuildGo (fun p c => .atom p c none) .tt .ff .not .and .or .iff .tt [.visit φ] []
  | _ + 1, .atom p c => .atom p c none
  | _ + 1, .tt => .tt
  | _ + 1, .ff => .ff
  | k + 1, .not φ => .not (markCut k φ)
  | k + 1, .and φ ψ => .and (markCut k φ) (markCut k ψ)
  | k + 1, .or φ ψ => .or (markCut k φ) (markCut k ψ)
  | k + 1, .iff φ ψ => .iff (markCut k φ) (markCut k ψ)

/-- For every depth `k`, `markCut k φ` and `mark φ` both give `φ` with no bound on any atom. -/
theorem markCut_eq : ∀ (k : Nat) (φ : Formula), markCut k φ = mark φ
  | 0, φ => by rw [markCut, Formula.rebuildGo_single, mark_eq_rebuild]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not φ => by simp only [markCut, mark, markCut_eq k φ]
  | k + 1, .and φ ψ | k + 1, .or φ ψ | k + 1, .iff φ ψ => by
    simp only [markCut, mark, markCut_eq k φ, markCut_eq k ψ]

/-- `mark` at bounded native stack (`mark_eq_markImpl`). -/
@[inline] def markImpl (φ : Formula) : Marked := markCut 64 φ

/-- `mark φ` and `markImpl φ` both give `φ` with no bound on any atom; `markImpl` does so at
bounded native stack. -/
@[csimp] theorem mark_eq_markImpl : @mark = @markImpl := by
  funext φ; exact (markCut_eq 64 φ).symm

/-- `φ.erase` is `rebuild` of `φ`, with each atom's bound dropped and the connectives kept. -/
theorem erase_eq_rebuild (φ : Marked) :
    φ.erase = rebuild (fun p c _ => .atom p c) .tt .ff .not .and .or .iff φ := by
  induction φ <;> simp only [erase, rebuild, *]

/-- `erase`, recursing natively to depth `k` and rebuilding the subformulas below it with
`rebuildGo` (`eraseCut_eq`). -/
def eraseCut : Nat → @& Marked → Formula
  | 0, φ => rebuildGo (fun p c _ => .atom p c) .tt .ff .not .and .or .iff .tt [.visit φ] []
  | _ + 1, .atom p c _ => .atom p c
  | _ + 1, .tt => .tt
  | _ + 1, .ff => .ff
  | k + 1, .not φ => .not (eraseCut k φ)
  | k + 1, .and φ ψ => .and (eraseCut k φ) (eraseCut k ψ)
  | k + 1, .or φ ψ => .or (eraseCut k φ) (eraseCut k ψ)
  | k + 1, .iff φ ψ => .iff (eraseCut k φ) (eraseCut k ψ)

/-- For every depth `k`, `eraseCut k φ` and `φ.erase` both give `φ` with the bounds of its atoms
dropped. -/
theorem eraseCut_eq : ∀ (k : Nat) (φ : Marked), eraseCut k φ = φ.erase
  | 0, φ => by rw [eraseCut, rebuildGo_single, erase_eq_rebuild]
  | _ + 1, .atom _ _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not φ => by simp only [eraseCut, erase, eraseCut_eq k φ]
  | k + 1, .and φ ψ | k + 1, .or φ ψ | k + 1, .iff φ ψ => by
    simp only [eraseCut, erase, eraseCut_eq k φ, eraseCut_eq k ψ]

/-- `erase` at bounded native stack (`erase_eq_eraseImpl`). -/
@[inline] def eraseImpl (φ : Marked) : Formula := eraseCut 64 φ

/-- `φ.erase` and `eraseImpl φ` both give `φ` with the bounds of its atoms dropped; `eraseImpl`
does so at bounded native stack. -/
@[csimp] theorem erase_eq_eraseImpl : @erase = @eraseImpl := by
  funext φ; exact (eraseCut_eq 64 φ).symm

/-- `pending n` of the formulas `todo`, the first outermost, prepended to `acc`, at
constant native stack (`pendingGo_cons`). -/
def pendingGo (n : Nat) : List Marked → List ListPoly → List ListPoly
  | [], acc => acc
  | .atom p _ (some d) :: todo, acc => pendingGo n todo (if d ≤ n then acc else p :: acc)
  | .atom p _ none :: todo, acc => pendingGo n todo (p :: acc)
  | .tt :: todo, acc | .ff :: todo, acc => pendingGo n todo acc
  | .not φ :: todo, acc => pendingGo n (φ :: todo) acc
  | .and φ ψ :: todo, acc | .or φ ψ :: todo, acc | .iff φ ψ :: todo, acc =>
    pendingGo n (ψ :: φ :: todo) acc
termination_by todo => (todo.map sizeOf).sum
decreasing_by all_goals (simp_wf; try omega)

/-- On `φ :: todo`, `pendingGo` prepends the atom polynomials of `φ` whose bounds are absent or
greater than `n` to `acc`, then processes `todo` with that accumulator. -/
theorem pendingGo_cons (n : Nat) :
    ∀ (φ : Marked) (todo : List Marked) (acc : List ListPoly),
      pendingGo n (φ :: todo) acc = pendingGo n todo (pending n φ acc)
  | .atom _ _ (some _), _, _ | .atom _ _ none, _, _ | .tt, _, _ | .ff, _, _ => by
    rw [pendingGo]; rfl
  | .not φ, todo, acc => by rw [pendingGo, pendingGo_cons n φ, pending]
  | .and φ ψ, todo, acc | .or φ ψ, todo, acc | .iff φ ψ, todo, acc => by
    rw [pendingGo, pendingGo_cons n ψ, pendingGo_cons n φ, pending]

/-- `pending n`, recursing natively to depth `k` and walking the subformulas below it with
`pendingGo` (`pendingCut_eq`). -/
def pendingCut (n : Nat) : Nat → @& Marked → List ListPoly → List ListPoly
  | 0, φ, acc => pendingGo n [φ] acc
  | _ + 1, .atom p _ (some d), acc => if d ≤ n then acc else p :: acc
  | _ + 1, .atom p _ none, acc => p :: acc
  | _ + 1, .tt, acc | _ + 1, .ff, acc => acc
  | k + 1, .not φ, acc => pendingCut n (k + 1) φ acc
  | k + 1, .and φ ψ, acc | k + 1, .or φ ψ, acc | k + 1, .iff φ ψ, acc =>
    pendingCut n (k + 1) φ (pendingCut n k ψ acc)

/-- For every cutoff `k`, `pendingCut n k φ acc` and `pending n φ acc` both prepend to `acc` the
atom polynomials of `φ` whose bounds are absent or greater than `n`. -/
theorem pendingCut_eq (n : Nat) :
    ∀ (k : Nat) (φ : Marked) (acc : List ListPoly), pendingCut n k φ acc = pending n φ acc
  | 0, φ, acc => by rw [pendingCut, pendingGo_cons, pendingGo]
  | _ + 1, .atom _ _ (some _), _ | _ + 1, .atom _ _ none, _ | _ + 1, .tt, _
  | _ + 1, .ff, _ => rfl
  | k + 1, .not φ, acc => by rw [pendingCut, pendingCut_eq n (k + 1) φ, pending]
  | k + 1, .and φ ψ, acc | k + 1, .or φ ψ, acc | k + 1, .iff φ ψ, acc => by
    rw [pendingCut, pendingCut_eq n k ψ, pendingCut_eq n (k + 1) φ, pending]

/-- `pending` at bounded native stack (`pending_eq_pendingImpl`). -/
@[inline] def pendingImpl (n : Nat) (φ : Marked) (acc : List ListPoly) : List ListPoly :=
  pendingCut n 64 φ acc

/-- `pending n φ acc` and `pendingImpl n φ acc` both prepend to `acc` the atom polynomials of `φ`
whose bounds are absent or greater than `n`; `pendingImpl` does so at bounded native stack. -/
@[csimp] theorem pending_eq_pendingImpl : @pending = @pendingImpl := by
  funext n φ acc; exact (pendingCut_eq n 64 φ acc).symm

/-- `atIndex` of the equations of the erased pending formulas `l`, in order, by a
tail-recursive traversal that stops at the equation (`eqGo_eq`). -/
def eqGo : List (Bool × Marked) → Nat → Nat ⊕ ListPoly
  | [], i => .inl i
  | (b, .atom p c _) :: l, i =>
    if isEq b c then (if i = 0 then .inr p else eqGo l (i - 1)) else eqGo l i
  | (_, .tt) :: l, i | (_, .ff) :: l, i => eqGo l i
  | (b, .not φ) :: l, i => eqGo ((!b, φ) :: l) i
  | (b, .and φ ψ) :: l, i => if b then eqGo l i else eqGo ((false, φ) :: (false, ψ) :: l) i
  | (b, .or φ ψ) :: l, i => if b then eqGo ((true, φ) :: (true, ψ) :: l) i else eqGo l i
  | (_, .iff _ _) :: l, i => eqGo l i
termination_by l => (l.map fun x => sizeOf x.2).sum
decreasing_by all_goals (simp_wf; (try simp only [List.map_cons, List.sum_cons]); try omega)

/-- `eqGo l i` is `atIndex` at `i` of the concatenated equations of the erased pending
formulas `l`. -/
theorem eqGo_eq : ∀ (l : List (Bool × Marked)) (i : Nat),
    eqGo l i = atIndex (l.flatMap fun x => equations x.1 x.2.erase) i
  | [], i => by simp [eqGo, atIndex]
  | (b, .atom p c _) :: l, i => by
    rw [eqGo]
    simp only [List.flatMap_cons, erase, equations_atom]
    by_cases h : isEq b c
    · simp only [h, ↓reduceIte, List.singleton_append, atIndex_cons]
      split
      · rfl
      · exact eqGo_eq l (i - 1)
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact eqGo_eq l i
  | (b, .tt) :: l, i => by rw [eqGo, eqGo_eq l i]; cases b <;> rfl
  | (b, .ff) :: l, i => by rw [eqGo, eqGo_eq l i]; cases b <;> rfl
  | (b, .not φ) :: l, i => by rw [eqGo, eqGo_eq ((!b, φ) :: l) i]; cases b <;> rfl
  | (b, .and φ ψ) :: l, i => by
    cases b
    · rw [eqGo]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eqGo_eq]
      simp [erase, equations_and, List.append_assoc]
    · rw [eqGo]
      simp only [↓reduceIte]
      rw [eqGo_eq]
      simp [erase, equations_and_true]
  | (b, .or φ ψ) :: l, i => by
    cases b
    · rw [eqGo]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eqGo_eq]
      simp [erase, equations_or_false]
    · rw [eqGo]
      simp only [↓reduceIte]
      rw [eqGo_eq]
      simp [erase, equations_or, List.append_assoc]
  | (b, .iff φ ψ) :: l, i => by rw [eqGo, eqGo_eq l i]; cases b <;> rfl
termination_by l => (l.map fun x => sizeOf x.2).sum
decreasing_by all_goals (simp_wf; (try simp only [List.map_cons, List.sum_cons]); try omega)

/-- `eqAt`, recursing natively to depth `k` and searching the subformulas below it with
`eqGo` (`eqAtCut_eq`). -/
def eqAtCut (k : UInt8) (b : Bool) (φ : @& Marked) (i : Nat) : Nat ⊕ ListPoly :=
  if k = 0 then eqGo [(b, φ)] i else
  match b, φ with
  | false, .atom p .eq _ => if i = 0 then .inr p else .inl (i - 1)
  | true, .atom p .ne _ => if i = 0 then .inr p else .inl (i - 1)
  | b, .not φ => eqAtCut k (!b) φ i
  | false, .and φ ψ =>
    match eqAtCut (k - 1) false φ i with
    | .inr p => .inr p
    | .inl j => eqAtCut k false ψ j
  | true, .or φ ψ =>
    match eqAtCut (k - 1) true φ i with
    | .inr p => .inr p
    | .inl j => eqAtCut k true ψ j
  | _, _ => .inl i
termination_by structural φ

/-- For every depth `k` and the equation list `L = equations b φ.erase`, `eqAtCut k b φ i` and
`eqAt b φ i` both return `.inr L[i]` for a zero-based index `i` in range and `.inl (i - L.length)`
otherwise. -/
theorem eqAtCut_eq (φ : Marked) :
    ∀ (k : UInt8) (b : Bool) (i : Nat), eqAtCut k b φ i = eqAt b φ i := by
  induction φ with
  | atom p c d =>
    intro k b i; unfold eqAtCut; split
    · simp [eqGo_eq, eqAt_eq]
    · cases b <;> cases c <;> rfl
  | tt | ff =>
    intro k b i; unfold eqAtCut; split
    · simp [eqGo_eq, eqAt_eq]
    · cases b <;> rfl
  | not φ ih =>
    intro k b i; unfold eqAtCut; split
    · simp [eqGo_eq, eqAt_eq]
    · cases b <;> simp only [eqAt, ih]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    intro k b i; unfold eqAtCut; split
    · simp [eqGo_eq, eqAt_eq]
    · cases b <;> simp only [eqAt, ihφ, ihψ]
  | iff φ ψ =>
    intro k b i; unfold eqAtCut; split
    · simp [eqGo_eq, eqAt_eq]
    · cases b <;> rfl

/-- `eqAt` at bounded native stack (`eqAt_eq_eqAtImpl`). -/
@[inline] def eqAtImpl (b : Bool) (φ : Marked) (i : Nat) : Nat ⊕ ListPoly := eqAtCut 64 b φ i

/-- For the equation list `L = equations b φ.erase`, `eqAt b φ i` and `eqAtImpl b φ i` both return
`.inr L[i]` for a zero-based index `i` in range and `.inl (i - L.length)` otherwise. `eqAtImpl`
does so at bounded native stack. -/
@[csimp] theorem eqAt_eq_eqAtImpl : @eqAt = @eqAtImpl := by
  funext b φ i; exact (eqAtCut_eq φ 64 b i).symm

/-- The atom case of `step`. -/
@[inline] def stepAtom (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) (k : Nat) (p : ListPoly)
    (c : Cmp) : Option Nat → Marked
  | some d =>
    if d ≤ n then .atom p c (some d)
    else atomOf k (if lastDegree n p = 0 then p else substWithTable n b nc T p) c
  | none => atomOf k (if lastDegree n p = 0 then p else substWithTable n b nc T p) c

/-- `step` is `rebuild` with atoms mapped by `stepAtom` and the connectives by `negate`, `conj`,
`disj` and `bicond`. -/
theorem step_eq_rebuild (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) (k : Nat)
    (φ : Marked) :
    step n b nc T k φ = rebuild (stepAtom n b nc T k) .tt .ff negate conj disj bicond φ := by
  induction φ with
  | atom p c d => cases d <;> rfl
  | tt | ff => rfl
  | not φ ih => simp only [step, rebuild, ih]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ | iff φ ψ ihφ ihψ => simp only [step, rebuild, ihφ, ihψ]

/-- `step`, recursing natively to depth `j` and rebuilding the subformulas below it with
`rebuildGo` (`stepCut_eq`). -/
def stepCut (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) (k : Nat) :
    Nat → @& Marked → Marked
  | 0, φ => rebuildGo (stepAtom n b nc T k) .tt .ff negate conj disj bicond .tt [.visit φ] []
  | _ + 1, .atom p c d => stepAtom n b nc T k p c d
  | _ + 1, .tt => .tt
  | _ + 1, .ff => .ff
  | j + 1, .not φ => (stepCut n b nc T k j φ).negate
  | j + 1, .and φ ψ => conj (stepCut n b nc T k j φ) (stepCut n b nc T k j ψ)
  | j + 1, .or φ ψ => disj (stepCut n b nc T k j φ) (stepCut n b nc T k j ψ)
  | j + 1, .iff φ ψ =>
    bicond (stepCut n b nc T k j φ) (stepCut n b nc T k j ψ)

/-- For every depth `j`, both retain atoms with stored bound at most `n`. For every other atom,
they retain its polynomial if its stored degree in coordinate `n` is zero and otherwise compute
the scaled rows using the supplied power lookup. They pass that result to `atomOf`, which folds a
recognized constant comparison and otherwise stores `top k` of the resulting polynomial when
`k ≠ 0`. -/
theorem stepCut_eq (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) (k : Nat) :
    ∀ (j : Nat) (φ : Marked), stepCut n b nc T k j φ = step n b nc T k φ
  | 0, φ => by rw [stepCut, rebuildGo_single, step_eq_rebuild]
  | _ + 1, .atom _ _ d => by cases d <;> rfl
  | _ + 1, .tt | _ + 1, .ff => rfl
  | j + 1, .not φ => by simp only [stepCut, step, stepCut_eq n b nc T k j φ]
  | j + 1, .and φ ψ | j + 1, .or φ ψ | j + 1, .iff φ ψ => by
    simp only [stepCut, step, stepCut_eq n b nc T k j φ, stepCut_eq n b nc T k j ψ]

/-- `step` at bounded native stack (`step_eq_stepImpl`). -/
@[inline] def stepImpl (n : Nat) (b : Int) (nc : Thunk ListPoly) (T : PowTrie) (k : Nat)
    (φ : Marked) : Marked :=
  stepCut n b nc T k 64 φ

/-- Both retain atoms with stored bound at most `n`. For every other atom, they retain its
polynomial if its stored degree in coordinate `n` is zero and otherwise compute the scaled rows
using the supplied power lookup. They pass that result to `atomOf`, which folds a recognized
constant comparison and otherwise stores `top k` of the resulting polynomial when `k ≠ 0`. -/
@[csimp] theorem step_eq_stepImpl : @step = @stepImpl := by
  funext n b nc T k φ; exact (stepCut_eq n b nc T k 64 φ).symm

/-- The table of powers for a step eliminating coordinate `n` from `φ`, empty when
nothing is shared. -/
def tableFor (n : Nat) (nc : Thunk ListPoly) (φ : Marked) : PowTrie :=
  let ps := pending n φ []
  if manyX n ps then tableOf n nc ps else .nil

/-- `tableFor n nc φ` is empty or a table of powers of `nc.get`. -/
theorem tableFor_spec (n : Nat) (nc : Thunk ListPoly) (φ : Marked) :
    PowTable n nc.get (tableFor n nc φ) := by
  unfold tableFor
  dsimp only
  split
  · exact tableOf_spec _ _ _
  · exact Or.inl rfl

/-- `batch` on `φ.erase` (`batch_eq`). A step bounds the atoms it builds below its
coordinate, for the steps after it, and not at all after the last step. -/
def batch : Nat → List Nat → Marked → Option Formula
  | _, [], φ => some φ.erase
  | m + 1, i :: is, φ =>
    match linear? m (pick (eqAt false φ i)) with
    | some (b, c) =>
      let nc := negThunk c
      batch m is (step m b nc (tableFor m nc φ) (if is.isEmpty then 0 else m) φ)
    | none => none
  | 0, _ :: _, _ => none

/-- On `φ` with bounds correct below `m`, `batch m sel φ` is `Gauss.batch m sel φ.erase`. -/
theorem batch_eq : ∀ (m : Nat) (sel : List Nat) (φ : Marked), φ.Good m →
    batch m sel φ = Gauss.batch m sel φ.erase
  | _, [], _, _ => by simp [batch, Gauss.batch]
  | m + 1, i :: is, φ, hφ => by
    simp only [batch, Gauss.batch, eqAt_eq, pick_atIndex]
    cases linear? m ((equations false φ.erase).getD i []) with
    | none => rfl
    | some bc =>
      obtain ⟨b, c⟩ := bc
      simp only
      cases is with
      | nil =>
        obtain ⟨h1, -⟩ := step_eq (b := b) (k := 0) (Nat.zero_le _)
          (tableFor_spec m (negThunk c) φ) φ hφ
        simp only [List.isEmpty_nil, ↓reduceIte, batch, Gauss.batch, h1]
      | cons j js =>
        obtain ⟨h1, h2⟩ := step_eq (b := b) (k := m) (Nat.le_refl _)
          (tableFor_spec m (negThunk c) φ) φ hφ
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        rw [batch_eq m _ _ h2, h1]
  | 0, _ :: _, _, _ => by simp [batch, Gauss.batch]

end Marked

/-- `batch` through `Marked.batch`, once the first pivot is found in `φ` itself, so
that an empty batch, or one whose first pivot fails, does not mark `φ`; a single step substitutes
directly. -/
def batchImpl (m : Nat) (sel : List Nat) (φ : Formula) : Option Formula :=
  match m, sel with
  | _, [] => some φ
  | m + 1, i :: is =>
    match linear? m (pick (eqAt false φ i)) with
    | some (b, c) =>
      if is.isEmpty then some (substKeep m b c φ)
      else Marked.batch (m + 1) (i :: is) (Marked.mark φ)
    | none => none
  | 0, _ :: _ => none

/-- Both process the supplied indices at coordinates `m - 1`, `m - 2`, and so on. At each
coordinate, use the zero-based index into `equations false` of the current formula. An
out-of-range index or a polynomial that fails `linear?` gives `none`. For a valid pivot,
`substKeep` passes polynomials of stored degree zero at that coordinate unchanged to `mkAtom`.
They return the final formula on success, and `none` if a requested step has no valid pivot or
no remaining coordinate. `batchImpl` enters `Marked.batch`
only for a multi-step selection with positive arity and a valid first linear pivot. -/
@[csimp] theorem batch_eq_batchImpl : @batch = @batchImpl := by
  funext m sel φ
  unfold batchImpl
  split
  · cases m <;> simp [batch]
  · rename_i m i is
    rw [eqAt_eq, pick_atIndex]
    split
    · rename_i b c h
      split
      · rename_i he
        cases is with
        | nil => simp only [batch, h]
        | cons _ _ => simp at he
      · rw [Marked.batch_eq _ _ _ (Marked.good_mark _ φ), Marked.erase_mark]
    · rename_i h
      simp only [batch, h]
  · simp [batch]

end Gauss

end Hex.VirtualSubst
