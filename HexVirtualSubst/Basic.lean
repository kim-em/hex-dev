/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormula
public import Std.Data.HashSet.Lemmas
public import Std.Data.TreeSet.Lemmas

@[expose] public section

/-!
List-form polynomials in the eliminated coordinate, and folding formula
constructors.

Virtual substitution runs on the kernel form of `Hex.RealFormula`: atoms are
`Hex.MvPoly.Kernel.PolyList Int` term lists with ordinary list arithmetic, so
the same definitions are evaluated by compiled code and by `decide +kernel`.
The eliminated variable is always the last coordinate `n` of an arity-`n+1`
formula.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula

/-- An integer polynomial as a sparse kernel term list. -/
abbrev ListPoly := MvPoly.Kernel.PolyList Int

namespace ListPoly

/-- Sum of canonical term lists. -/
def add (p q : ListPoly) : ListPoly := MvPoly.Kernel.add p q
/-- Product of canonical term lists. -/
def mul (p q : ListPoly) : ListPoly := MvPoly.Kernel.mul p q
/-- Negation. -/
def neg (p : ListPoly) : ListPoly := MvPoly.Kernel.neg p
/-- Difference. -/
def sub (p q : ListPoly) : ListPoly := MvPoly.Kernel.sub p q
/-- Integer scalar multiple. -/
def smul (c : Int) (p : ListPoly) : ListPoly := MvPoly.Kernel.smul c p

/-- The constant `c` in `n` coordinates. -/
def const (n : Nat) (c : Int) : ListPoly :=
  if c = 0 then [] else [(MvPoly.Kernel.zeroExp n, c)]

/-- The value of a polynomial all of whose exponents vanish. -/
def constVal? (p : ListPoly) : Option Int :=
  if p.all (fun t => t.1.all (· == 0)) then some (p.foldr (fun t s => t.2 + s) 0)
  else none

/-- Exponent of the eliminated coordinate `n` in an exponent list. -/
def lastExp (n : Nat) (e : List Nat) : Nat := e.getD n 0

/-- Maximum exponent of coordinate `n`. -/
def lastDegree (n : Nat) (p : ListPoly) : Nat :=
  p.foldr (fun t d => max (lastExp n t.1) d) 0

/-- Coefficient of `x^k`, where `x` is coordinate `n`, as a polynomial in the
first `n` coordinates. -/
def coeff (n k : Nat) (p : ListPoly) : ListPoly :=
  MvPoly.Kernel.normalize
    (p.filterMap fun t => if lastExp n t.1 = k then some (t.1.take n, t.2) else none)

/-- The three coefficients `(α, β, γ)` of `α*x² + β*x + γ`. -/
structure Quadratic where
  a : ListPoly
  b : ListPoly
  c : ListPoly
  deriving DecidableEq, Repr

/-- Coefficients of a polynomial of degree at most two in coordinate `n`. -/
def quadratic (n : Nat) (p : ListPoly) : Quadratic :=
  ⟨coeff n 2 p, coeff n 1 p, coeff n 0 p⟩

/-- Number of terms. -/
def termCount (p : ListPoly) : Nat := p.length

end ListPoly

open ListPoly

/-- Exact integer comparison with zero. -/
def evalCmp (c : Cmp) (v : Int) : Bool :=
  match c with
  | .eq => v == 0 | .ne => v != 0
  | .lt => decide (v < 0) | .le => decide (v ≤ 0)
  | .gt => decide (0 < v) | .ge => decide (0 ≤ v)

/-- The comparison obtained by negating the compared value. -/
def negCmp : Cmp → Cmp
  | .eq => .eq | .ne => .ne | .lt => .gt | .le => .ge | .gt => .lt | .ge => .le

/-- Formula syntax in kernel form. -/
abbrev Formula := Kernel.Body

/-- An atom, folded to a truth value when its polynomial is constant. -/
def mkAtom (p : ListPoly) (c : Cmp) : Formula :=
  match constVal? p with
  | some v => if evalCmp c v then .tt else .ff
  | none => .atom p c

/-- Negation with constant folding. -/
def mkNot : Formula → Formula
  | .tt => .ff
  | .ff => .tt
  | p => .not p

/-- Conjunction with constant folding. -/
def mkAnd (p q : Formula) : Formula :=
  match p, q with
  | .ff, _ => .ff
  | _, .ff => .ff
  | .tt, q => q
  | p, .tt => p
  | p, q => .and p q

/-- Disjunction with constant folding. -/
def mkOr (p q : Formula) : Formula :=
  match p, q with
  | .tt, _ => .tt
  | _, .tt => .tt
  | .ff, q => q
  | p, .ff => p
  | p, q => .or p q

/-- The literal `false`. -/
def isFalse : Formula → Bool
  | .ff => true
  | _ => false

theorem isFalse_iff (p : Formula) : isFalse p = true ↔ p = .ff := by
  cases p <;> simp [isFalse]

/-- `List.foldr f b as`, recursing natively through the first `k` elements and folding the
rest with core's array-based `List.foldr`, so that short lists skip the array copy and long
ones run at bounded native stack (`foldrCut_eq`). -/
@[specialize] def foldrCut {α β : Type} (f : α → β → β) (b : β) : Nat → List α → β
  | _, [] => b
  | 0, as => as.foldr f b
  | k + 1, a :: as => f a (foldrCut f b k as)

theorem foldrCut_eq {α β : Type} (f : α → β → β) (b : β) :
    ∀ k (as : List α), foldrCut f b k as = as.foldr f b
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | k + 1, a :: as => by rw [foldrCut, foldrCut_eq f b k as]; rfl

/-- Disjunction of a list. -/
def mkOrList : List Formula → Formula
  | [] => .ff
  | p :: ps => mkOr p (mkOrList ps)

/-- `mkOrList` as a right fold, which compiled code runs at bounded native stack
(`mkOrList_eq_mkOrListImpl`). -/
def mkOrListImpl (ps : List Formula) : Formula := foldrCut mkOr .ff 64 ps

@[csimp] theorem mkOrList_eq_mkOrListImpl : @mkOrList = @mkOrListImpl := by
  funext ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [mkOrList, mkOrListImpl, foldrCut_eq, List.foldr_cons] at ih ⊢; rw [ih]

namespace Formula

theorem sizeOf_pos (φ : Formula) : 0 < sizeOf φ := by
  cases φ <;> simp only [Kernel.Body.atom.sizeOf_spec, Kernel.Body.tt.sizeOf_spec,
    Kernel.Body.ff.sizeOf_spec, Kernel.Body.not.sizeOf_spec, Kernel.Body.and.sizeOf_spec,
    Kernel.Body.or.sizeOf_spec] <;> omega

/-- `f` folded over the nodes of `todo` in preorder, right child first. The pending
subformulas are held on a list, so compiled code runs at constant native stack
(`walk_cons`). -/
@[specialize] def walk {β : Type} (f : β → Formula → β) : β → List Formula → β
  | b, [] => b
  | b, .atom p c :: todo => walk f (f b (.atom p c)) todo
  | b, .tt :: todo => walk f (f b .tt) todo
  | b, .ff :: todo => walk f (f b .ff) todo
  | b, .not p :: todo => walk f (f b (.not p)) (p :: todo)
  | b, .and p q :: todo => walk f (f b (.and p q)) (q :: p :: todo)
  | b, .or p q :: todo => walk f (f b (.or p q)) (q :: p :: todo)
termination_by _ todo => (todo.map sizeOf).sum
decreasing_by all_goals (simp_wf; (try simp only [List.map_cons, List.sum_cons]); try omega)

/-- `f` folded over the nodes of `φ` in preorder, right child first: what `walk` computes. -/
def fold {β : Type} (f : β → Formula → β) (b : β) : Formula → β
  | .atom p c => f b (.atom p c)
  | .tt => f b .tt
  | .ff => f b .ff
  | .not p => fold f (f b (.not p)) p
  | .and p q => fold f (fold f (f b (.and p q)) q) p
  | .or p q => fold f (fold f (f b (.or p q)) q) p

theorem walk_cons {β : Type} (f : β → Formula → β) :
    ∀ (φ : Formula) (b : β) (todo : List Formula), walk f b (φ :: todo) = walk f (fold f b φ) todo
  | .atom _ _, _, _ | .tt, _, _ | .ff, _, _ => by rw [walk]; rfl
  | .not p, b, todo => by rw [walk, walk_cons f p]; rfl
  | .and p q, b, todo => by rw [walk, walk_cons f q, walk_cons f p]; rfl
  | .or p q, b, todo => by rw [walk, walk_cons f q, walk_cons f p]; rfl

theorem walk_single {β : Type} (f : β → Formula → β) (b : β) (φ : Formula) :
    walk f b [φ] = fold f b φ := by
  rw [walk_cons, walk]

/-- Number of nodes in the expanded tree. -/
def nodeCount : Formula → Nat
  | .atom _ _ | .tt | .ff => 1
  | .not p => 1 + nodeCount p
  | .and p q | .or p q => 1 + nodeCount p + nodeCount q

theorem fold_nodeCount (φ : Formula) (b : Nat) :
    fold (fun n _ => n + 1) b φ = b + nodeCount φ := by
  induction φ generalizing b <;> simp only [fold, nodeCount, *] <;> omega

/-- `nodeCount`, recursing natively to depth `k` and walking the subformulas below it
(`nodeCountCut_eq`). -/
def nodeCountCut : Nat → @& Formula → Nat
  | 0, φ => walk (fun n _ => n + 1) 0 [φ]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => 1
  | k + 1, .not p => 1 + nodeCountCut k p
  | k + 1, .and p q | k + 1, .or p q => 1 + nodeCountCut k p + nodeCountCut k q

theorem nodeCountCut_eq : ∀ (k : Nat) (φ : Formula), nodeCountCut k φ = nodeCount φ
  | 0, φ => by rw [nodeCountCut, walk_single, fold_nodeCount, Nat.zero_add]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not p => by simp only [nodeCountCut, nodeCount, nodeCountCut_eq k p]
  | k + 1, .and p q | k + 1, .or p q => by
    simp only [nodeCountCut, nodeCount, nodeCountCut_eq k p, nodeCountCut_eq k q]

/-- `nodeCount` at bounded native stack (`nodeCount_eq_nodeCountImpl`), answering a leaf
without the depth counter. -/
@[inline] def nodeCountImpl (φ : Formula) : Nat :=
  match φ with
  | .atom _ _ | .tt | .ff => 1
  | φ => nodeCountCut 64 φ

@[csimp] theorem nodeCount_eq_nodeCountImpl : @nodeCount = @nodeCountImpl := by
  funext φ; cases φ <;> first | rfl | exact (nodeCountCut_eq 64 _).symm

/-- Total number of polynomial terms over all atom occurrences. -/
def termCount : Formula → Nat
  | .atom p _ => p.length
  | .tt | .ff => 0
  | .not p => termCount p
  | .and p q | .or p q => termCount p + termCount q

/-- `n` plus the terms of `φ` if it is an atom. -/
def addTerms (n : Nat) : Formula → Nat
  | .atom p _ => n + p.length
  | _ => n

theorem fold_termCount (φ : Formula) (b : Nat) : fold addTerms b φ = b + termCount φ := by
  induction φ generalizing b <;> simp only [fold, termCount, addTerms, *] <;> omega

/-- `termCount`, recursing natively to depth `k` and walking the subformulas below it
(`termCountCut_eq`). -/
def termCountCut : Nat → @& Formula → Nat
  | 0, φ => walk addTerms 0 [φ]
  | _ + 1, .atom p _ => p.length
  | _ + 1, .tt | _ + 1, .ff => 0
  | k + 1, .not p => termCountCut k p
  | k + 1, .and p q | k + 1, .or p q => termCountCut k p + termCountCut k q

theorem termCountCut_eq : ∀ (k : Nat) (φ : Formula), termCountCut k φ = termCount φ
  | 0, φ => by rw [termCountCut, walk_single, fold_termCount, Nat.zero_add]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not p => by simp only [termCountCut, termCount, termCountCut_eq k p]
  | k + 1, .and p q | k + 1, .or p q => by
    simp only [termCountCut, termCount, termCountCut_eq k p, termCountCut_eq k q]

/-- `termCount` at bounded native stack (`termCount_eq_termCountImpl`), answering a leaf
without the depth counter. -/
@[inline] def termCountImpl (φ : Formula) : Nat :=
  match φ with
  | .atom p _ => p.length
  | .tt | .ff => 0
  | φ => termCountCut 64 φ

@[csimp] theorem termCount_eq_termCountImpl : @termCount = @termCountImpl := by
  funext φ; cases φ <;> first | rfl | exact (termCountCut_eq 64 _).symm

/-- Atom polynomials in left-to-right order, with repetitions, prepended to `acc`. -/
def polysOnto : Formula → List ListPoly → List ListPoly
  | .atom p _, acc => p :: acc
  | .tt, acc | .ff, acc => acc
  | .not p, acc => polysOnto p acc
  | .and p q, acc | .or p q, acc => polysOnto p (polysOnto q acc)

/-- `ps` with the polynomial of `φ` prepended if it is an atom. -/
def consPoly (ps : List ListPoly) : Formula → List ListPoly
  | .atom p _ => p :: ps
  | _ => ps

theorem fold_polys (φ : Formula) (acc : List ListPoly) : fold consPoly acc φ = polysOnto φ acc := by
  induction φ generalizing acc <;> simp only [fold, polysOnto, consPoly, *]

/-- `polysOnto`, recursing natively to depth `k` and walking the subformulas below it, right
child first so that prepending keeps the atoms in left-to-right order (`polysCut_eq`). -/
def polysCut : Nat → @& Formula → List ListPoly → List ListPoly
  | 0, φ, acc => walk consPoly acc [φ]
  | _ + 1, .atom p _, acc => p :: acc
  | _ + 1, .tt, acc | _ + 1, .ff, acc => acc
  | k + 1, .not p, acc => polysCut k p acc
  | k + 1, .and p q, acc | k + 1, .or p q, acc => polysCut k p (polysCut k q acc)

theorem polysCut_eq : ∀ (k : Nat) (φ : Formula) (acc : List ListPoly),
    polysCut k φ acc = polysOnto φ acc
  | 0, φ, acc => by rw [polysCut, walk_single, fold_polys]
  | _ + 1, .atom _ _, _ | _ + 1, .tt, _ | _ + 1, .ff, _ => rfl
  | k + 1, .not p, acc => by simp only [polysCut, polysOnto, polysCut_eq k p]
  | k + 1, .and p q, acc | k + 1, .or p q, acc => by
    simp only [polysCut, polysOnto, polysCut_eq k p, polysCut_eq k q]

/-- `polysOnto` at bounded native stack (`polysOnto_eq_polysOntoImpl`). -/
@[inline] def polysOntoImpl (φ : Formula) (acc : List ListPoly) : List ListPoly := polysCut 64 φ acc

@[csimp] theorem polysOnto_eq_polysOntoImpl : @polysOnto = @polysOntoImpl := by
  funext φ acc; exact (polysCut_eq 64 φ acc).symm

/-- Atom polynomials in left-to-right order, with repetitions, in time linear in the
formula. -/
def polys (φ : Formula) : List ListPoly := polysOnto φ []

theorem polysOnto_eq (φ : Formula) (acc : List ListPoly) : polysOnto φ acc = polys φ ++ acc := by
  induction φ generalizing acc with
  | atom p c => rfl
  | tt | ff => rfl
  | not p ih => exact ih acc
  | and p q ihp ihq | or p q ihp ihq =>
    show polysOnto p (polysOnto q acc) = polysOnto p (polysOnto q []) ++ acc
    simp only [ihp, ihq, List.append_nil, List.append_assoc]

@[simp] theorem polys_atom (p : ListPoly) (c : Cmp) : polys (.atom p c) = [p] := rfl
@[simp] theorem polys_tt : polys .tt = [] := rfl
@[simp] theorem polys_ff : polys .ff = [] := rfl
@[simp] theorem polys_not (p : Formula) : polys (.not p) = polys p := rfl
@[simp] theorem polys_and (p q : Formula) : polys (.and p q) = polys p ++ polys q := by
  show polysOnto p (polysOnto q []) = _
  rw [polysOnto_eq, polysOnto_eq, List.append_nil]
@[simp] theorem polys_or (p q : Formula) : polys (.or p q) = polys p ++ polys q := by
  show polysOnto p (polysOnto q []) = _
  rw [polysOnto_eq, polysOnto_eq, List.append_nil]

/-- Maximum exponent of coordinate `n` over all atoms. -/
def lastDegree (n : Nat) : Formula → Nat
  | .atom p _ => ListPoly.lastDegree n p
  | .tt | .ff => 0
  | .not p => lastDegree n p
  | .and p q | .or p q => max (lastDegree n p) (lastDegree n q)

/-- The larger of `d` and the degree in coordinate `n` of `φ` if it is an atom. -/
def maxDegree (n d : Nat) : Formula → Nat
  | .atom p _ => max d (ListPoly.lastDegree n p)
  | _ => d

theorem fold_lastDegree (n : Nat) (φ : Formula) (d : Nat) :
    fold (maxDegree n) d φ = max d (lastDegree n φ) := by
  induction φ generalizing d <;> simp only [fold, lastDegree, maxDegree, *] <;> omega

/-- `lastDegree n`, recursing natively to depth `k` and walking the subformulas below it
(`lastDegreeCut_eq`). -/
def lastDegreeCut (n : Nat) : Nat → @& Formula → Nat
  | 0, φ => walk (maxDegree n) 0 [φ]
  | _ + 1, .atom p _ => ListPoly.lastDegree n p
  | _ + 1, .tt | _ + 1, .ff => 0
  | k + 1, .not p => lastDegreeCut n k p
  | k + 1, .and p q | k + 1, .or p q => max (lastDegreeCut n k p) (lastDegreeCut n k q)

theorem lastDegreeCut_eq (n : Nat) :
    ∀ (k : Nat) (φ : Formula), lastDegreeCut n k φ = lastDegree n φ
  | 0, φ => by rw [lastDegreeCut, walk_single, fold_lastDegree, Nat.zero_max]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not p => by simp only [lastDegreeCut, lastDegree, lastDegreeCut_eq n k p]
  | k + 1, .and p q | k + 1, .or p q => by
    simp only [lastDegreeCut, lastDegree, lastDegreeCut_eq n k p, lastDegreeCut_eq n k q]

/-- `lastDegree` at bounded native stack (`lastDegree_eq_lastDegreeImpl`). -/
@[inline] def lastDegreeImpl (n : Nat) (φ : Formula) : Nat := lastDegreeCut n 64 φ

@[csimp] theorem lastDegree_eq_lastDegreeImpl : @lastDegree = @lastDegreeImpl := by
  funext n φ; exact (lastDegreeCut_eq n 64 φ).symm

/-- Canonicalize every atom polynomial, combining repeated exponents and
removing zero terms. -/
def normalizeAtoms : Formula → Formula
  | .atom p c => .atom (MvPoly.Kernel.normalize p) c
  | .tt => .tt
  | .ff => .ff
  | .not p => .not (normalizeAtoms p)
  | .and p q => .and (normalizeAtoms p) (normalizeAtoms q)
  | .or p q => .or (normalizeAtoms p) (normalizeAtoms q)

/-- `φ` folded bottom-up into `β`: atoms by `g`, `true` and `false` by `t` and `f`, and the
connectives by `onNot`, `onAnd` and `onOr`. -/
def rebuild {β : Type} (g : ListPoly → Cmp → β) (t f : β) (onNot : β → β)
    (onAnd onOr : β → β → β) : Formula → β
  | .atom p c => g p c
  | .tt => t
  | .ff => f
  | .not p => onNot (rebuild g t f onNot onAnd onOr p)
  | .and p q => onAnd (rebuild g t f onNot onAnd onOr p) (rebuild g t f onNot onAnd onOr q)
  | .or p q => onOr (rebuild g t f onNot onAnd onOr p) (rebuild g t f onNot onAnd onOr q)

/-- Pending work of `rebuildGo`: a subformula to fold, or a connective to apply to the
folded children on top of the result list. -/
inductive Build where
  | visit (φ : Formula)
  | not
  | and
  | or

/-- A bound on the steps `rebuildGo` takes for one pending item. -/
noncomputable def Build.cost : Build → Nat
  | .visit φ => 2 * sizeOf φ
  | _ => 1

/-- `rebuild` run over the pending work `todo` onto the results `rs`, at constant native
stack (`rebuildGo_visit`). `d` is returned if the results run out, which they do not. -/
def rebuildGo {β : Type} (g : ListPoly → Cmp → β) (t f : β) (onNot : β → β)
    (onAnd onOr : β → β → β) (d : β) : List Build → List β → β
  | [], [] => d
  | [], r :: _ => r
  | .visit (.atom p c) :: todo, rs => rebuildGo g t f onNot onAnd onOr d todo (g p c :: rs)
  | .visit .tt :: todo, rs => rebuildGo g t f onNot onAnd onOr d todo (t :: rs)
  | .visit .ff :: todo, rs => rebuildGo g t f onNot onAnd onOr d todo (f :: rs)
  | .visit (.not p) :: todo, rs => rebuildGo g t f onNot onAnd onOr d (.visit p :: .not :: todo) rs
  | .visit (.and p q) :: todo, rs =>
    rebuildGo g t f onNot onAnd onOr d (.visit p :: .visit q :: .and :: todo) rs
  | .visit (.or p q) :: todo, rs =>
    rebuildGo g t f onNot onAnd onOr d (.visit p :: .visit q :: .or :: todo) rs
  | .not :: todo, [] => rebuildGo g t f onNot onAnd onOr d todo []
  | .not :: todo, r :: rs => rebuildGo g t f onNot onAnd onOr d todo (onNot r :: rs)
  | .and :: todo, [] => rebuildGo g t f onNot onAnd onOr d todo []
  | .and :: todo, [r] => rebuildGo g t f onNot onAnd onOr d todo [r]
  | .and :: todo, r :: s :: rs => rebuildGo g t f onNot onAnd onOr d todo (onAnd s r :: rs)
  | .or :: todo, [] => rebuildGo g t f onNot onAnd onOr d todo []
  | .or :: todo, [r] => rebuildGo g t f onNot onAnd onOr d todo [r]
  | .or :: todo, r :: s :: rs => rebuildGo g t f onNot onAnd onOr d todo (onOr s r :: rs)
termination_by todo => (todo.map Build.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals simp [Build.cost]
  all_goals first | omega | exact sizeOf_pos _

theorem rebuildGo_visit {β : Type} (g : ListPoly → Cmp → β) (t f : β) (onNot : β → β)
    (onAnd onOr : β → β → β) (d : β) :
    ∀ (φ : Formula) (todo : List Build) (rs : List β),
      rebuildGo g t f onNot onAnd onOr d (.visit φ :: todo) rs =
        rebuildGo g t f onNot onAnd onOr d todo (rebuild g t f onNot onAnd onOr φ :: rs)
  | .atom _ _, _, _ | .tt, _, _ | .ff, _, _ => by rw [rebuildGo]; rfl
  | .not p, todo, rs => by
    rw [rebuildGo, rebuildGo_visit g t f onNot onAnd onOr d p, rebuildGo]; rfl
  | .and p q, todo, rs => by
    rw [rebuildGo, rebuildGo_visit g t f onNot onAnd onOr d p,
      rebuildGo_visit g t f onNot onAnd onOr d q, rebuildGo]; rfl
  | .or p q, todo, rs => by
    rw [rebuildGo, rebuildGo_visit g t f onNot onAnd onOr d p,
      rebuildGo_visit g t f onNot onAnd onOr d q, rebuildGo]; rfl

theorem rebuildGo_single {β : Type} (g : ListPoly → Cmp → β) (t f : β) (onNot : β → β)
    (onAnd onOr : β → β → β) (d : β) (φ : Formula) :
    rebuildGo g t f onNot onAnd onOr d [.visit φ] [] = rebuild g t f onNot onAnd onOr φ := by
  rw [rebuildGo_visit, rebuildGo]

theorem normalizeAtoms_eq_rebuild (φ : Formula) :
    normalizeAtoms φ =
      rebuild (fun p c => .atom (MvPoly.Kernel.normalize p) c) .tt .ff .not .and .or φ := by
  induction φ <;> simp only [normalizeAtoms, rebuild, *]

/-- `normalizeAtoms`, recursing natively to depth `k` and rebuilding the subformulas below it
with `rebuildGo` (`normalizeCut_eq`). -/
def normalizeCut : Nat → @& Formula → Formula
  | 0, φ => rebuildGo (fun p c => .atom (MvPoly.Kernel.normalize p) c) .tt .ff .not .and .or .tt
      [.visit φ] []
  | _ + 1, .atom p c => .atom (MvPoly.Kernel.normalize p) c
  | _ + 1, .tt => .tt
  | _ + 1, .ff => .ff
  | k + 1, .not p => .not (normalizeCut k p)
  | k + 1, .and p q => .and (normalizeCut k p) (normalizeCut k q)
  | k + 1, .or p q => .or (normalizeCut k p) (normalizeCut k q)

theorem normalizeCut_eq : ∀ (k : Nat) (φ : Formula), normalizeCut k φ = normalizeAtoms φ
  | 0, φ => by rw [normalizeCut, rebuildGo_single, normalizeAtoms_eq_rebuild]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not p => by simp only [normalizeCut, normalizeAtoms, normalizeCut_eq k p]
  | k + 1, .and p q | k + 1, .or p q => by
    simp only [normalizeCut, normalizeAtoms, normalizeCut_eq k p, normalizeCut_eq k q]

/-- `normalizeAtoms` at bounded native stack (`normalizeAtoms_eq_normalizeAtomsImpl`). -/
@[inline] def normalizeAtomsImpl (φ : Formula) : Formula := normalizeCut 64 φ

@[csimp] theorem normalizeAtoms_eq_normalizeAtomsImpl : @normalizeAtoms = @normalizeAtomsImpl := by
  funext φ; exact (normalizeCut_eq 64 φ).symm

/-- The first atom polynomial whose degree in coordinate `n` exceeds `bound`. -/
def offending? (n bound : Nat) (p : Formula) : Option (ListPoly × Nat) :=
  (polys p).find? (fun q => bound < ListPoly.lastDegree n q) |>.map
    fun q => (q, ListPoly.lastDegree n q)

end Formula

/-- Truth of a formula when every atom polynomial has the sign `σ p`. -/
def signEval (σ : ListPoly → Int) : Formula → Bool
  | .atom p c => evalCmp c (σ p)
  | .tt => true
  | .ff => false
  | .not p => !signEval σ p
  | .and p q => signEval σ p && signEval σ q
  | .or p q => signEval σ p || signEval σ q

/-- A connective of `signGo` waiting for the value of its first operand. -/
inductive SignFrame where
  | not
  | and (q : Formula)
  | or (q : Formula)

/-- A bound on the steps `signGo` takes for one pending connective. -/
noncomputable def SignFrame.cost : SignFrame → Nat
  | .not => 1
  | .and q | .or q => 3 * sizeOf q + 2

/-- A bound on the steps `signGo` takes from its current state. -/
noncomputable def signCost : Formula ⊕ Bool → Nat
  | .inl φ => 3 * sizeOf φ + 1
  | .inr _ => 0

/-- `signEval σ` with the pending connectives on the list `k`, at constant native stack:
`.inl φ` evaluates `φ`, and `.inr v` returns the value `v` to `k` (`signGo_inl`). Like
`&&` and `||`, a connective skips its second operand when the first decides it. -/
def signGo (σ : ListPoly → Int) : Formula ⊕ Bool → List SignFrame → Bool
  | .inl (.atom p c), k => signGo σ (.inr (evalCmp c (σ p))) k
  | .inl .tt, k => signGo σ (.inr true) k
  | .inl .ff, k => signGo σ (.inr false) k
  | .inl (.not p), k => signGo σ (.inl p) (.not :: k)
  | .inl (.and p q), k => signGo σ (.inl p) (.and q :: k)
  | .inl (.or p q), k => signGo σ (.inl p) (.or q :: k)
  | .inr v, [] => v
  | .inr v, .not :: k => signGo σ (.inr !v) k
  | .inr v, .and q :: k => if v then signGo σ (.inl q) k else signGo σ (.inr false) k
  | .inr v, .or q :: k => if v then signGo σ (.inr true) k else signGo σ (.inl q) k
termination_by s k => signCost s + (k.map SignFrame.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals simp [signCost, SignFrame.cost]
  all_goals omega

theorem signGo_inl (σ : ListPoly → Int) :
    ∀ (φ : Formula) (k : List SignFrame), signGo σ (.inl φ) k = signGo σ (.inr (signEval σ φ)) k
  | .atom _ _, _ | .tt, _ | .ff, _ => by rw [signGo]; rfl
  | .not p, k => by rw [signGo, signGo_inl σ p, signGo]; rfl
  | .and p q, k => by
    rw [signGo, signGo_inl σ p, signGo]
    simp only [signEval]
    cases signEval σ p <;> simp [signGo_inl σ q]
  | .or p q, k => by
    rw [signGo, signGo_inl σ p, signGo]
    simp only [signEval]
    cases signEval σ p <;> simp [signGo_inl σ q]

/-- `signEval σ`, recursing natively to depth `k` and evaluating the subformulas below it with
`signGo` (`signCut_eq`). -/
def signCut (σ : ListPoly → Int) : Nat → @& Formula → Bool
  | 0, φ => signGo σ (.inl φ) []
  | _ + 1, .atom p c => evalCmp c (σ p)
  | _ + 1, .tt => true
  | _ + 1, .ff => false
  | k + 1, .not p => !signCut σ k p
  | k + 1, .and p q => signCut σ k p && signCut σ (k + 1) q
  | k + 1, .or p q => signCut σ k p || signCut σ (k + 1) q

theorem signCut_eq (σ : ListPoly → Int) :
    ∀ (k : Nat) (φ : Formula), signCut σ k φ = signEval σ φ
  | 0, φ => by rw [signCut, signGo_inl, signGo]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not p => by simp only [signCut, signEval, signCut_eq σ k p]
  | k + 1, .and p q | k + 1, .or p q => by
    simp only [signCut, signEval, signCut_eq σ k p, signCut_eq σ (k + 1) q]

/-- `signEval` at bounded native stack (`signEval_eq_signEvalImpl`). -/
@[inline] def signEvalImpl (σ : ListPoly → Int) (φ : Formula) : Bool := signCut σ 64 φ

@[csimp] theorem signEval_eq_signEvalImpl : @signEval = @signEvalImpl := by
  funext σ φ; exact (signCut_eq σ 64 φ).symm

/-- Remove repeated polynomials, keeping last occurrences. This is the kernel-reduced form:
each entry is compared with the distinct entries after it, `O(m²)` comparisons for `m`
entries, which replays faster under `decide +kernel` than sorting. Compiled code runs
`dedupImpl` instead (`dedup_eq_dedupImpl`). -/
noncomputable def dedup : List ListPoly → List ListPoly
  | [] => []
  | a :: as => let r := dedup as; if a ∈ r then r else a :: r

theorem mem_dedup {a : ListPoly} {l : List ListPoly} : a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons b bs ih =>
    simp only [dedup]
    split
    · rename_i h
      constructor
      · intro ha; exact List.mem_cons_of_mem _ (ih.mp ha)
      · intro ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact h
        · exact ih.mpr ha
    · simp [ih]

/-- `dedup` with the entries already kept in a hash set beside the list. -/
def dedupAux : List ListPoly → List ListPoly × Std.HashSet ListPoly
  | [] => ([], ∅)
  | a :: as =>
    let rs := dedupAux as
    if rs.2.contains a then rs else (a :: rs.1, rs.2.insert a)

/-- A copy of `dedup` for `dedupImpl`'s short lists: compiled code calling `dedup` itself
would run `dedupImpl` (`dedup_eq_dedupImpl`). -/
def dedupShort : List ListPoly → List ListPoly
  | [] => []
  | a :: as => let r := dedupShort as; if a ∈ r then r else a :: r

theorem dedupShort_eq : ∀ l : List ListPoly, dedupShort l = dedup l
  | [] => rfl
  | a :: as => by simp only [dedupShort, dedup, dedupShort_eq as]

/-- `dedup` by hash-set membership: each entry is hashed and looked up, and inserted when
new. For keys of bounded size and well-distributed hashes this is expected amortized
constant time per entry (resizing rehashes the kept entries), against `dedup`'s
comparisons with every kept entry. Lists of at most two entries skip
the hash set, whose allocation costs more than their one comparison. -/
def dedupImpl (ps : List ListPoly) : List ListPoly :=
  match ps with
  | [] | [_] | [_, _] => dedupShort ps
  | _ => (dedupAux ps).1

theorem dedupAux_spec : ∀ l : List ListPoly,
    (dedupAux l).1 = dedup l ∧ ∀ x, (dedupAux l).2.contains x = decide (x ∈ dedup l)
  | [] => by simp [dedupAux, dedup]
  | a :: as => by
    obtain ⟨h1, h2⟩ := dedupAux_spec as
    have e : dedupAux (a :: as) = if (dedupAux as).2.contains a then dedupAux as
        else (a :: (dedupAux as).1, (dedupAux as).2.insert a) := rfl
    have d : dedup (a :: as) = if a ∈ dedup as then dedup as else a :: dedup as := rfl
    rw [e, d, h2 a]
    by_cases ha : a ∈ dedup as
    · simp only [ha, decide_true, ite_true]
      exact ⟨h1, h2⟩
    · simp only [ha, decide_false, Bool.false_eq_true, ite_false]
      refine ⟨by rw [h1], fun x => ?_⟩
      rw [Std.HashSet.contains_insert, h2 x]
      by_cases hx : x = a
      · subst hx; simp
      · simp [List.mem_cons, hx, Ne.symm hx]

@[csimp] theorem dedup_eq_dedupImpl : @dedup = @dedupImpl := by
  funext l
  match l with
  | [] | [_] | [_, _] => exact (dedupShort_eq _).symm
  | _ :: _ :: _ :: _ => exact (dedupAux_spec _).1.symm

/-- Insert `a` before the first entry `b` with `le a b`. -/
def insertLE {α : Type _} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if le a b then a :: b :: bs else b :: insertLE le a bs

theorem insertLE_append {α : Type _} (le : α → α → Bool) (a : α) :
    ∀ (l₁ l₂ : List α), (∀ b ∈ l₁, le a b = false) → (∀ c ∈ l₂, le a c = true) →
      insertLE le a (l₁ ++ l₂) = l₁ ++ a :: l₂
  | [], [], _, _ => rfl
  | [], c :: cs, _, h₂ => by simp [insertLE, h₂ c (List.mem_cons_self)]
  | b :: bs, l₂, h₁, h₂ => by
    simp only [List.cons_append, insertLE, h₁ b List.mem_cons_self, Bool.false_eq_true, ite_false]
    rw [insertLE_append le a bs l₂ (fun x hx => h₁ x (List.mem_cons_of_mem _ hx)) h₂]

/-- Insertion sort by a total preorder `le` is the stable `List.mergeSort`, so code may run
the `O(m log m)` merge sort where the kernel reduces the insertion sort. -/
theorem foldr_insertLE {α : Type _} (le : α → α → Bool)
    (trans : ∀ a b c : α, le a b → le b c → le a c) (total : ∀ a b : α, le a b || le b a) :
    ∀ l : List α, l.foldr (insertLE le) [] = l.mergeSort le
  | [] => by simp
  | a :: l => by
    obtain ⟨l₁, l₂, h1, h2, h3⟩ := List.mergeSort_cons trans total a l
    have s := List.pairwise_mergeSort trans total (a :: l)
    rw [h1, List.pairwise_append] at s
    rw [List.foldr_cons, foldr_insertLE le trans total l, h2, h1]
    apply insertLE_append
    · intro b hb; simpa using h3 b hb
    · intro c hc; exact (List.pairwise_cons.mp s.2.1).1 c hc

namespace ListPoly

/-- Lexicographic comparison of exponent vectors. -/
def cmpExps : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compare a b with
    | .eq => cmpExps as bs
    | o => o

/-- Lexicographic comparison of polynomials in list form, term by term. -/
def cmp : ListPoly → ListPoly → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | s :: ss, t :: ts =>
    match cmpExps s.1 t.1 with
    | .eq =>
      match compare s.2 t.2 with
      | .eq => cmp ss ts
      | o => o
    | o => o

theorem cmpExps_eq : cmpExps = List.compareLex compare := by
  funext a b
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [cmpExps, List.compareLex]
      cases compare x y <;> simp [ih]

/-- `cmp` is the lexicographic order of term lists, each term compared by its exponent
vector and then its coefficient. -/
theorem cmp_eq : cmp = List.compareLex (lexOrd (α := List Nat) (β := Int)).compare := by
  funext p q
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons s ss ih =>
    cases q with
    | nil => rfl
    | cons t ts =>
      have e : (lexOrd (α := List Nat) (β := Int)).compare s t =
          (cmpExps s.1 t.1).then (compare s.2 t.2) := by
        rw [cmpExps_eq]; rfl
      simp only [cmp, List.compareLex, e]
      cases cmpExps s.1 t.1 <;> cases compare s.2 t.2 <;> simp [Ordering.then, ih]

instance : Std.TransCmp cmp := by
  rw [cmp_eq]; exact inferInstance

instance : Std.LawfulEqCmp cmp := by
  rw [cmp_eq]; exact inferInstance

/-- A binary tree of polynomials. Built by `Tree.insert` from `.leaf`, it is a
search tree ordered by `cmp`, and `Tree.toList` lists its entries in that
order. -/
inductive Tree where
  | leaf
  | node (l : Tree) (p : ListPoly) (r : Tree)

/-- Insert `p` unless it is already present. -/
def Tree.insert (p : ListPoly) : Tree → Tree
  | .leaf => .node .leaf p .leaf
  | .node l q r =>
    match cmp p q with
    | .lt => .node (l.insert p) q r
    | .gt => .node l q (r.insert p)
    | .eq => .node l q r

/-- The entries in order, prepended to `acc`. -/
def Tree.toList : Tree → List ListPoly → List ListPoly
  | .leaf, acc => acc
  | .node l p r, acc => l.toList (p :: r.toList acc)

/-- The distinct entries of `ps`, in `cmp` order. Each entry costs comparisons
along one path of the tree, rather than against every distinct entry as in
`dedup`; the tree is not rebalanced, so on adversarial orders a path can be as
long as the number of distinct entries. Compiled code runs `distinctImpl`, on a
balanced tree (`distinct_eq_distinctImpl`). -/
noncomputable def distinct (ps : List ListPoly) : List ListPoly :=
  (ps.foldl (fun (t : Tree) p => t.insert p) .leaf).toList []

/-- Strictly increasing in `cmp`. -/
abbrev Sorted (l : List ListPoly) : Prop := l.Pairwise fun a b => cmp a b = .lt

theorem Tree.toList_acc : ∀ (t : Tree) (acc : List ListPoly), t.toList acc = t.toList [] ++ acc
  | .leaf, _ => rfl
  | .node l p r, acc => by
    rw [Tree.toList, Tree.toList, toList_acc l, toList_acc l (p :: r.toList []), toList_acc r]
    simp

theorem Tree.toList_node (l : Tree) (p : ListPoly) (r : Tree) :
    (Tree.node l p r).toList [] = l.toList [] ++ p :: r.toList [] := by
  rw [Tree.toList, toList_acc l]

theorem Tree.mem_insert (p x : ListPoly) :
    ∀ t : Tree, x ∈ (t.insert p).toList [] ↔ x = p ∨ x ∈ t.toList []
  | .leaf => by simp [Tree.insert, Tree.toList]
  | .node l q r => by
    unfold Tree.insert
    split
    · simp only [toList_node, List.mem_append, List.mem_cons, mem_insert p x l]
      by_cases hp : x = p <;> simp [hp]
    · simp only [toList_node, List.mem_append, List.mem_cons, mem_insert p x r]
      by_cases hp : x = p <;> simp [hp]
    · rename_i h
      have e := Std.LawfulEqCmp.eq_of_compare h
      subst e
      simp only [toList_node, List.mem_append, List.mem_cons]
      by_cases hp : x = p <;> simp [hp]

theorem Tree.sorted_insert (p : ListPoly) :
    ∀ t : Tree, Sorted (t.toList []) → Sorted ((t.insert p).toList [])
  | .leaf, _ => by simp [Tree.insert, Tree.toList]
  | .node l q r, h => by
    simp only [Sorted, toList_node, List.pairwise_append, List.pairwise_cons, List.mem_cons] at h
    obtain ⟨hl, ⟨hq, hr⟩, hlr⟩ := h
    unfold Tree.insert
    split
    · rename_i hpq
      simp only [Sorted, toList_node, List.pairwise_append, List.pairwise_cons, List.mem_cons]
      refine ⟨sorted_insert p l hl, ⟨hq, hr⟩, fun a ha b hb => ?_⟩
      rcases (mem_insert p a l).mp ha with rfl | ha
      · rcases hb with rfl | hb
        · exact hpq
        · exact Std.TransCmp.lt_trans hpq (hq b hb)
      · exact hlr a ha b hb
    · rename_i hpq
      have hqp : cmp q p = .lt := Std.OrientedCmp.gt_iff_lt.mp hpq
      simp only [Sorted, toList_node, List.pairwise_append, List.pairwise_cons, List.mem_cons]
      refine ⟨hl, ⟨fun b hb => ?_, sorted_insert p r hr⟩, fun a ha b hb => ?_⟩
      · rcases (mem_insert p b r).mp hb with rfl | hb
        · exact hqp
        · exact hq b hb
      · rcases hb with rfl | hb
        · exact hlr a ha b (.inl rfl)
        · rcases (mem_insert p b r).mp hb with rfl | hb
          · exact Std.TransCmp.lt_trans (hlr a ha q (.inl rfl)) hqp
          · exact hlr a ha b (.inr hb)
    · simp only [Sorted, toList_node, List.pairwise_append, List.pairwise_cons, List.mem_cons]
      exact ⟨hl, ⟨hq, hr⟩, hlr⟩

/-- Two lists strictly increasing for an asymmetric relation, with the same members,
are equal. -/
theorem eq_of_pairwise {α : Type _} {r : α → α → Prop} (asymm : ∀ a b, r a b → ¬ r b a) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise r → l₂.Pairwise r → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using h b
  | a :: _, [], _, _, h => by simpa using h a
  | a :: as, b :: bs, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have irr : ∀ x, ¬ r x x := fun x hx => asymm x x hx hx
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).mp (.head _)) with e | ha
      · exact e
      rcases List.mem_cons.mp ((h b).mpr (.head _)) with e | hb
      · exact e.symm
      exact absurd (h₁.1 b hb) (asymm _ _ (h₂.1 a ha))
    subst hab
    congr 1
    apply eq_of_pairwise asymm h₁.2 h₂.2
    intro x
    constructor
    · intro hx
      rcases List.mem_cons.mp ((h x).mp (.tail _ hx)) with rfl | hx'
      · exact absurd (h₁.1 _ hx) (irr _)
      · exact hx'
    · intro hx
      rcases List.mem_cons.mp ((h x).mpr (.tail _ hx)) with rfl | hx'
      · exact absurd (h₂.1 _ hx) (irr _)
      · exact hx'

theorem cmp_asymm (a b : ListPoly) : cmp a b = .lt → ¬ cmp b a = .lt := by
  intro h h'
  rw [Std.OrientedCmp.gt_iff_lt.mpr h] at h'
  exact nomatch h'

theorem foldl_insert : ∀ (ps : List ListPoly) (t : Tree), Sorted (t.toList []) →
    Sorted ((ps.foldl (fun (t : Tree) p => t.insert p) t).toList []) ∧
      ∀ x, x ∈ (ps.foldl (fun (t : Tree) p => t.insert p) t).toList [] ↔ x ∈ ps ∨ x ∈ t.toList []
  | [], _, h => ⟨h, by simp⟩
  | p :: ps, t, h => by
    obtain ⟨h₁, h₂⟩ := foldl_insert ps (t.insert p) (Tree.sorted_insert p t h)
    refine ⟨h₁, fun x => ?_⟩
    simp only [List.foldl_cons, h₂, Tree.mem_insert, List.mem_cons]
    by_cases hp : x = p <;> simp [hp]

/-- A copy of `distinct` for `distinctImpl`'s short lists: compiled code calling
`distinct` itself would run `distinctImpl` (`distinct_eq_distinctImpl`). -/
def distinctShort (ps : List ListPoly) : List ListPoly :=
  (ps.foldl (fun (t : Tree) p => t.insert p) .leaf).toList []

/-- `distinct` by a balanced search tree (`Std.TreeSet`): `O(m log (d + 1))` calls of
`cmp` for `m` entries with `d` distinct ones (`distinct_eq_distinctImpl`). Lists of at
most 48 entries use `distinctShort`, whose unbalanced tree is cheaper to build at that
size. -/
def distinctImpl (ps : List ListPoly) : List ListPoly :=
  if (ps.drop 48).isEmpty then distinctShort ps else (Std.TreeSet.ofList ps cmp).toList

@[csimp] theorem distinct_eq_distinctImpl : @distinct = @distinctImpl := by
  funext ps
  unfold distinctImpl
  split
  · rfl
  obtain ⟨h₁, h₂⟩ := foldl_insert ps .leaf (by simp [Tree.toList])
  apply eq_of_pairwise cmp_asymm h₁ Std.TreeSet.ordered_toList
  intro x
  rw [h₂, Std.TreeSet.mem_toList, Std.TreeSet.mem_ofList, List.contains_iff_mem]
  simp [Tree.toList]

end ListPoly

namespace Formula

/-- The position of a comparison in a fixed order. -/
def cmpRank : Cmp → Nat
  | .eq => 0 | .ne => 1 | .lt => 2 | .le => 3 | .gt => 4 | .ge => 5

/-- The position of a formula's constructor in a fixed order. -/
def ctorRank : Formula → Nat
  | .atom .. => 0 | .tt => 1 | .ff => 2 | .not _ => 3 | .and .. => 4 | .or .. => 5

/-- A lexicographic total order on formulas: constructors, then their fields. -/
def cmp : Formula → Formula → Ordering
  | .atom p c, .atom q d => (ListPoly.cmp p q).then (compare (cmpRank c) (cmpRank d))
  | .not p, .not q => cmp p q
  | .and p q, .and r s => (cmp p r).then (cmp q s)
  | .or p q, .or r s => (cmp p r).then (cmp q s)
  | φ, ψ => compare (ctorRank φ) (ctorRank ψ)

/-- `cmp` on each pair of `l` in turn, stopping at the first that is not `.eq`. The pending
pairs are held on the list, so compiled code runs at constant native stack (`cmpGo_cons`). -/
def cmpGo : List (Formula × Formula) → Ordering
  | [] => .eq
  | (.atom p c, .atom q d) :: rest =>
    ((ListPoly.cmp p q).then (compare (cmpRank c) (cmpRank d))).then (cmpGo rest)
  | (.not p, .not q) :: rest => cmpGo ((p, q) :: rest)
  | (.and p q, .and r s) :: rest => cmpGo ((p, r) :: (q, s) :: rest)
  | (.or p q, .or r s) :: rest => cmpGo ((p, r) :: (q, s) :: rest)
  | (φ, ψ) :: rest => (compare (ctorRank φ) (ctorRank ψ)).then (cmpGo rest)
termination_by l => (l.map fun x => sizeOf x.1).sum
decreasing_by
  all_goals (simp_wf; (try simp only [List.map_cons, List.sum_cons]))
  all_goals (first | omega | (have := sizeOf_pos φ; omega) | (have := sizeOf_pos (.atom p c); omega))

theorem cmpGo_cons (φ : Formula) :
    ∀ (ψ : Formula) (rest : List (Formula × Formula)), cmpGo ((φ, ψ) :: rest) = (cmp φ ψ).then (cmpGo rest) := by
  induction φ with
  | atom p c => intro ψ rest; cases ψ <;> simp [cmpGo, cmp, Ordering.then_assoc, ctorRank]
  | tt | ff => intro ψ rest; cases ψ <;> simp [cmpGo, cmp, ctorRank]
  | not p ih => intro ψ rest; cases ψ <;> simp [cmpGo, cmp, ih, ctorRank]
  | and p q ihp ihq | or p q ihp ihq =>
    intro ψ rest; cases ψ <;> simp [cmpGo, cmp, ihp, ihq, Ordering.then_assoc, ctorRank]

/-- `cmp`, recursing natively to depth `k` and comparing the subformulas below it with
`cmpGo` (`cmpCut_eq`). -/
def cmpCut : Nat → @& Formula → @& Formula → Ordering
  | 0, φ, ψ => cmpGo [(φ, ψ)]
  | _ + 1, .atom p c, .atom q d => (ListPoly.cmp p q).then (compare (cmpRank c) (cmpRank d))
  | k + 1, .not p, .not q => cmpCut k p q
  | k + 1, .and p q, .and r s => (cmpCut k p r).then (cmpCut k q s)
  | k + 1, .or p q, .or r s => (cmpCut k p r).then (cmpCut k q s)
  | _ + 1, φ, ψ => compare (ctorRank φ) (ctorRank ψ)

theorem cmpCut_eq (k : Nat) : ∀ (φ ψ : Formula), cmpCut k φ ψ = cmp φ ψ := by
  induction k with
  | zero => intro φ ψ; rw [cmpCut, cmpGo_cons, cmpGo]; cases cmp φ ψ <;> rfl
  | succ k ih => intro φ ψ; cases φ <;> cases ψ <;> simp [cmpCut, cmp, ih]

/-- `cmp` at bounded native stack (`cmp_eq_cmpImpl`). -/
@[inline] def cmpImpl (φ ψ : Formula) : Ordering := cmpCut 64 φ ψ

@[csimp] theorem cmp_eq_cmpImpl : @cmp = @cmpImpl := by
  funext φ ψ; exact (cmpCut_eq 64 φ ψ).symm

/-- Remove repeated formulas, keeping last occurrences in their order, in `O(m log m)`
comparisons: a stable sort by `cmp`, the first entry of each run of equal formulas, and a
sort back by position. `cmp` is a lexicographic total order whose `.eq` is equality, so
this keeps the same entries in the same order as the quadratic keep-last deduplication.
Compiled code only, in the reference certificate producer. -/
def dedup (φs : List Formula) : List Formula :=
  let tagged := φs.reverse.zipIdx
  let sorted := tagged.mergeSort fun a b => cmp a.1 b.1 != .gt
  let firsts := sorted.foldr (init := []) fun a acc => match acc with
    | b :: rest => if cmp a.1 b.1 == .eq then a :: rest else a :: b :: rest
    | [] => [a]
  ((firsts.mergeSort fun a b => a.2 ≤ b.2).map (·.1)).reverse

end Formula

end Hex.VirtualSubst
