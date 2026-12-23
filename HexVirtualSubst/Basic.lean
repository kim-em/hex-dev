/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexBasic.Sort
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
  /-- The coefficient `α` of `x²`. -/
  a : ListPoly
  /-- The coefficient `β` of `x`. -/
  b : ListPoly
  /-- The constant coefficient `γ`. -/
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

/-- Biconditional with constant folding. -/
def mkIff (p q : Formula) : Formula :=
  match p, q with
  | .tt, q => q
  | .ff, q => mkNot q
  | p, .tt => p
  | p, .ff => mkNot p
  | p, q => .iff p q

/-- The literal `false`. -/
def isFalse : Formula → Bool
  | .ff => true
  | _ => false

/-- `isFalse p` holds exactly when `p` is the literal `false`. -/
theorem isFalse_iff (p : Formula) : isFalse p = true ↔ p = .ff := by
  cases p <;> simp [isFalse]

/-- `List.foldr f b as`, recursing natively through the first `k` elements and folding the
rest with core's array-based `List.foldr`, so that short lists skip the array copy and long
ones run at bounded native stack (`foldrCut_eq`). -/
@[specialize] def foldrCut {α β : Type} (f : α → β → β) (b : β) : Nat → List α → β
  | _, [] => b
  | 0, as => as.foldr f b
  | k + 1, a :: as => f a (foldrCut f b k as)

/-- `foldrCut f b k as` equals `as.foldr f b` for every cutoff `k`. -/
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

/-- Both functions right-fold the constant-folding disjunction `mkOr` over the list, starting
from `false`. -/
@[csimp] theorem mkOrList_eq_mkOrListImpl : @mkOrList = @mkOrListImpl := by
  funext ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [mkOrList, mkOrListImpl, foldrCut_eq, List.foldr_cons] at ih ⊢; rw [ih]

namespace Formula

/-- Every formula has positive `sizeOf`. -/
theorem sizeOf_pos (φ : Formula) : 0 < sizeOf φ := by
  cases φ <;> simp only [Kernel.Body.atom.sizeOf_spec, Kernel.Body.tt.sizeOf_spec,
    Kernel.Body.ff.sizeOf_spec, Kernel.Body.not.sizeOf_spec, Kernel.Body.and.sizeOf_spec,
    Kernel.Body.or.sizeOf_spec, Kernel.Body.iff.sizeOf_spec] <;> omega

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
  | b, .iff p q :: todo => walk f (f b (.iff p q)) (q :: p :: todo)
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
  | .iff p q => fold f (fold f (f b (.iff p q)) q) p

/-- Walking a list headed by `φ` folds `φ` first and then walks the rest of the list. -/
theorem walk_cons {β : Type} (f : β → Formula → β) :
    ∀ (φ : Formula) (b : β) (todo : List Formula), walk f b (φ :: todo) = walk f (fold f b φ) todo
  | .atom _ _, _, _ | .tt, _, _ | .ff, _, _ => by rw [walk]; rfl
  | .not p, b, todo => by rw [walk, walk_cons f p]; rfl
  | .and p q, b, todo => by rw [walk, walk_cons f q, walk_cons f p]; rfl
  | .or p q, b, todo => by rw [walk, walk_cons f q, walk_cons f p]; rfl
  | .iff p q, b, todo => by rw [walk, walk_cons f q, walk_cons f p]; rfl

/-- Walking the singleton list `[φ]` is folding over `φ`. -/
theorem walk_single {β : Type} (f : β → Formula → β) (b : β) (φ : Formula) :
    walk f b [φ] = fold f b φ := by
  rw [walk_cons, walk]

/-- Number of nodes in the expanded tree. -/
def nodeCount : Formula → Nat
  | .atom _ _ | .tt | .ff => 1
  | .not p => 1 + nodeCount p
  | .and p q | .or p q | .iff p q => 1 + nodeCount p + nodeCount q

/-- Folding the successor function over `φ` from `b` gives `b + nodeCount φ`. -/
theorem fold_nodeCount (φ : Formula) (b : Nat) :
    fold (fun n _ => n + 1) b φ = b + nodeCount φ := by
  induction φ generalizing b <;> simp only [fold, nodeCount, *] <;> omega

/-- `nodeCount`, recursing natively to depth `k` and walking the subformulas below it
(`nodeCountCut_eq`). -/
def nodeCountCut : Nat → @& Formula → Nat
  | 0, φ => walk (fun n _ => n + 1) 0 [φ]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => 1
  | k + 1, .not p => 1 + nodeCountCut k p
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => 1 + nodeCountCut k p + nodeCountCut k q

/-- For every cutoff `k`, `nodeCountCut k φ` is `nodeCount φ`, the number of syntax nodes of
`φ`. -/
theorem nodeCountCut_eq : ∀ (k : Nat) (φ : Formula), nodeCountCut k φ = nodeCount φ
  | 0, φ => by rw [nodeCountCut, walk_single, fold_nodeCount, Nat.zero_add]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not p => by simp only [nodeCountCut, nodeCount, nodeCountCut_eq k p]
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => by
    simp only [nodeCountCut, nodeCount, nodeCountCut_eq k p, nodeCountCut_eq k q]

/-- `nodeCount` at bounded native stack (`nodeCount_eq_nodeCountImpl`), answering a leaf
without the depth counter. -/
@[inline] def nodeCountImpl (φ : Formula) : Nat :=
  match φ with
  | .atom _ _ | .tt | .ff => 1
  | φ => nodeCountCut 64 φ

/-- `nodeCountImpl φ`, like `nodeCount φ`, is the number of syntax nodes of `φ`. -/
@[csimp] theorem nodeCount_eq_nodeCountImpl : @nodeCount = @nodeCountImpl := by
  funext φ; cases φ <;> first | rfl | exact (nodeCountCut_eq 64 _).symm

/-- Total number of polynomial terms over all atom occurrences. -/
def termCount : Formula → Nat
  | .atom p _ => p.length
  | .tt | .ff => 0
  | .not p => termCount p
  | .and p q | .or p q | .iff p q => termCount p + termCount q

/-- `n` plus the terms of `φ` if it is an atom. -/
def addTerms (n : Nat) : Formula → Nat
  | .atom p _ => n + p.length
  | _ => n

/-- Folding `addTerms` over `φ` from `b` gives `b + termCount φ`. -/
theorem fold_termCount (φ : Formula) (b : Nat) : fold addTerms b φ = b + termCount φ := by
  induction φ generalizing b <;> simp only [fold, termCount, addTerms, *] <;> omega

/-- `termCount`, recursing natively to depth `k` and walking the subformulas below it
(`termCountCut_eq`). -/
def termCountCut : Nat → @& Formula → Nat
  | 0, φ => walk addTerms 0 [φ]
  | _ + 1, .atom p _ => p.length
  | _ + 1, .tt | _ + 1, .ff => 0
  | k + 1, .not p => termCountCut k p
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => termCountCut k p + termCountCut k q

/-- For every cutoff `k`, `termCountCut k φ` is `termCount φ`, the total number of terms stored in
the atom polynomials of `φ`. -/
theorem termCountCut_eq : ∀ (k : Nat) (φ : Formula), termCountCut k φ = termCount φ
  | 0, φ => by rw [termCountCut, walk_single, fold_termCount, Nat.zero_add]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not p => by simp only [termCountCut, termCount, termCountCut_eq k p]
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => by
    simp only [termCountCut, termCount, termCountCut_eq k p, termCountCut_eq k q]

/-- `termCount` at bounded native stack (`termCount_eq_termCountImpl`), answering a leaf
without the depth counter. -/
@[inline] def termCountImpl (φ : Formula) : Nat :=
  match φ with
  | .atom p _ => p.length
  | .tt | .ff => 0
  | φ => termCountCut 64 φ

/-- `termCountImpl φ`, like `termCount φ`, is the total number of terms stored in the atom
polynomials of `φ`. -/
@[csimp] theorem termCount_eq_termCountImpl : @termCount = @termCountImpl := by
  funext φ; cases φ <;> first | rfl | exact (termCountCut_eq 64 _).symm

/-- Atom polynomials in left-to-right order, with repetitions, prepended to `acc`. -/
def polysOnto : Formula → List ListPoly → List ListPoly
  | .atom p _, acc => p :: acc
  | .tt, acc | .ff, acc => acc
  | .not p, acc => polysOnto p acc
  | .and p q, acc | .or p q, acc | .iff p q, acc => polysOnto p (polysOnto q acc)

/-- `ps` with the polynomial of `φ` prepended if it is an atom. -/
def consPoly (ps : List ListPoly) : Formula → List ListPoly
  | .atom p _ => p :: ps
  | _ => ps

/-- Folding `consPoly` over `φ` from `acc` returns the atom polynomials of `φ` in left-to-right
order, with repetitions, followed by `acc`. -/
theorem fold_polys (φ : Formula) (acc : List ListPoly) : fold consPoly acc φ = polysOnto φ acc := by
  induction φ generalizing acc <;> simp only [fold, polysOnto, consPoly, *]

/-- `polysOnto`, recursing natively to depth `k` and walking the subformulas below it, right
child first so that prepending keeps the atoms in left-to-right order (`polysCut_eq`). -/
def polysCut : Nat → @& Formula → List ListPoly → List ListPoly
  | 0, φ, acc => walk consPoly acc [φ]
  | _ + 1, .atom p _, acc => p :: acc
  | _ + 1, .tt, acc | _ + 1, .ff, acc => acc
  | k + 1, .not p, acc => polysCut k p acc
  | k + 1, .and p q, acc | k + 1, .or p q, acc | k + 1, .iff p q, acc =>
    polysCut k p (polysCut k q acc)

/-- For every cutoff `k`, `polysCut k φ acc` is `polysOnto φ acc`: the atom polynomials of `φ` in
left-to-right order, followed by `acc`. -/
theorem polysCut_eq : ∀ (k : Nat) (φ : Formula) (acc : List ListPoly),
    polysCut k φ acc = polysOnto φ acc
  | 0, φ, acc => by rw [polysCut, walk_single, fold_polys]
  | _ + 1, .atom _ _, _ | _ + 1, .tt, _ | _ + 1, .ff, _ => rfl
  | k + 1, .not p, acc => by simp only [polysCut, polysOnto, polysCut_eq k p]
  | k + 1, .and p q, acc | k + 1, .or p q, acc | k + 1, .iff p q, acc => by
    simp only [polysCut, polysOnto, polysCut_eq k p, polysCut_eq k q]

/-- `polysOnto` at bounded native stack (`polysOnto_eq_polysOntoImpl`). -/
@[inline] def polysOntoImpl (φ : Formula) (acc : List ListPoly) : List ListPoly := polysCut 64 φ acc

/-- `polysOntoImpl φ acc`, like `polysOnto φ acc`, is the list of atom polynomials of `φ` in
left-to-right order, followed by `acc`. -/
@[csimp] theorem polysOnto_eq_polysOntoImpl : @polysOnto = @polysOntoImpl := by
  funext φ acc; exact (polysCut_eq 64 φ acc).symm

/-- Atom polynomials in left-to-right order, with repetitions, in time linear in the
formula. -/
def polys (φ : Formula) : List ListPoly := polysOnto φ []

/-- `polysOnto φ acc` is `polys φ` followed by `acc`. -/
theorem polysOnto_eq (φ : Formula) (acc : List ListPoly) : polysOnto φ acc = polys φ ++ acc := by
  induction φ generalizing acc with
  | atom p c => rfl
  | tt | ff => rfl
  | not p ih => exact ih acc
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    show polysOnto p (polysOnto q acc) = polysOnto p (polysOnto q []) ++ acc
    simp only [ihp, ihq, List.append_nil, List.append_assoc]

/-- `polys` of an atom is the singleton list of its polynomial. -/
@[simp] theorem polys_atom (p : ListPoly) (c : Cmp) : polys (.atom p c) = [p] := rfl
/-- `polys` of `true`; `simp` uses it as a definitional step, which leaves no constant in the proof
term. -/
@[simp] theorem polys_tt : polys .tt = [] := rfl
/-- `polys` of `false`; `simp` uses it as a definitional step, which leaves no constant in the proof
term. -/
@[simp] theorem polys_ff : polys .ff = [] := rfl
/-- `polys` of a negation; `simp` uses it as a definitional step, which leaves no constant in the
proof term. -/
@[simp] theorem polys_not (p : Formula) : polys (.not p) = polys p := rfl
/-- `polys` of a conjunction is the concatenation of the conjuncts' polynomial lists. -/
@[simp] theorem polys_and (p q : Formula) : polys (.and p q) = polys p ++ polys q := by
  show polysOnto p (polysOnto q []) = _
  rw [polysOnto_eq, polysOnto_eq, List.append_nil]
/-- `polys` of a disjunction is the concatenation of the disjuncts' polynomial lists. -/
@[simp] theorem polys_or (p q : Formula) : polys (.or p q) = polys p ++ polys q := by
  show polysOnto p (polysOnto q []) = _
  rw [polysOnto_eq, polysOnto_eq, List.append_nil]
/-- `polys` of a biconditional is the concatenation of its two sides' polynomial lists. -/
@[simp] theorem polys_iff (p q : Formula) : polys (.iff p q) = polys p ++ polys q := by
  show polysOnto p (polysOnto q []) = _
  rw [polysOnto_eq, polysOnto_eq, List.append_nil]

/-- Maximum exponent of coordinate `n` over all atoms. -/
def lastDegree (n : Nat) : Formula → Nat
  | .atom p _ => ListPoly.lastDegree n p
  | .tt | .ff => 0
  | .not p => lastDegree n p
  | .and p q | .or p q | .iff p q => max (lastDegree n p) (lastDegree n q)

/-- The larger of `d` and the degree in coordinate `n` of `φ` if it is an atom. -/
def maxDegree (n d : Nat) : Formula → Nat
  | .atom p _ => max d (ListPoly.lastDegree n p)
  | _ => d

/-- Folding `maxDegree n` over `φ` from `d` gives the larger of `d` and `lastDegree n φ`. -/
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
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q =>
    max (lastDegreeCut n k p) (lastDegreeCut n k q)

/-- For every cutoff `k`, `lastDegreeCut n k φ` is `lastDegree n φ`, the maximum exponent of
coordinate `n` over the atoms of `φ`. -/
theorem lastDegreeCut_eq (n : Nat) :
    ∀ (k : Nat) (φ : Formula), lastDegreeCut n k φ = lastDegree n φ
  | 0, φ => by rw [lastDegreeCut, walk_single, fold_lastDegree, Nat.zero_max]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not p => by simp only [lastDegreeCut, lastDegree, lastDegreeCut_eq n k p]
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => by
    simp only [lastDegreeCut, lastDegree, lastDegreeCut_eq n k p, lastDegreeCut_eq n k q]

/-- `lastDegree` at bounded native stack (`lastDegree_eq_lastDegreeImpl`). -/
@[inline] def lastDegreeImpl (n : Nat) (φ : Formula) : Nat := lastDegreeCut n 64 φ

/-- `lastDegreeImpl n φ`, like `lastDegree n φ`, is the maximum exponent of coordinate `n` over
the atoms of `φ`. -/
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
  | .iff p q => .iff (normalizeAtoms p) (normalizeAtoms q)

/-- The biconditional `(¬a ∨ b) ∧ (¬b ∨ a)` built from the given connectives. -/
@[inline] def expandIff {β : Type} (onNot : β → β) (onAnd onOr : β → β → β) (a b : β) : β :=
  onAnd (onOr (onNot a) b) (onOr (onNot b) a)

/-- `φ` folded bottom-up into `β`: atoms by `g`, `true` and `false` by `t` and `f`, and the
connectives by `onNot`, `onAnd`, `onOr` and `onIff`. -/
def rebuild {β : Type} (g : ListPoly → Cmp → β) (t f : β) (onNot : β → β)
    (onAnd onOr onIff : β → β → β) : Formula → β
  | .atom p c => g p c
  | .tt => t
  | .ff => f
  | .not p => onNot (rebuild g t f onNot onAnd onOr onIff p)
  | .and p q => onAnd (rebuild g t f onNot onAnd onOr onIff p) (rebuild g t f onNot onAnd onOr onIff q)
  | .or p q => onOr (rebuild g t f onNot onAnd onOr onIff p) (rebuild g t f onNot onAnd onOr onIff q)
  | .iff p q =>
    onIff (rebuild g t f onNot onAnd onOr onIff p) (rebuild g t f onNot onAnd onOr onIff q)

/-- Pending work of `rebuildGo`: a subformula to fold, or a connective to apply to the
folded children on top of the result list. -/
inductive Build where
  | visit (φ : Formula)
  | not
  | and
  | or
  | iff

/-- A bound on the steps `rebuildGo` takes for one pending item. -/
noncomputable def Build.cost : Build → Nat
  | .visit φ => 2 * sizeOf φ
  | _ => 1

/-- `rebuild` run over the pending work `todo` onto the results `rs`, at constant native
stack (`rebuildGo_visit`). `d` is returned if the results run out, which they do not. -/
def rebuildGo {β : Type} (g : ListPoly → Cmp → β) (t f : β) (onNot : β → β)
    (onAnd onOr onIff : β → β → β) (d : β) : List Build → List β → β
  | [], [] => d
  | [], r :: _ => r
  | .visit (.atom p c) :: todo, rs => rebuildGo g t f onNot onAnd onOr onIff d todo (g p c :: rs)
  | .visit .tt :: todo, rs => rebuildGo g t f onNot onAnd onOr onIff d todo (t :: rs)
  | .visit .ff :: todo, rs => rebuildGo g t f onNot onAnd onOr onIff d todo (f :: rs)
  | .visit (.not p) :: todo, rs => rebuildGo g t f onNot onAnd onOr onIff d (.visit p :: .not :: todo) rs
  | .visit (.and p q) :: todo, rs =>
    rebuildGo g t f onNot onAnd onOr onIff d (.visit p :: .visit q :: .and :: todo) rs
  | .visit (.or p q) :: todo, rs =>
    rebuildGo g t f onNot onAnd onOr onIff d (.visit p :: .visit q :: .or :: todo) rs
  | .visit (.iff p q) :: todo, rs =>
    rebuildGo g t f onNot onAnd onOr onIff d (.visit p :: .visit q :: .iff :: todo) rs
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
  all_goals first | omega | exact sizeOf_pos _

/-- Running `rebuildGo` on a pending `.visit φ` pushes the `rebuild` of `φ` onto the results and
continues with the remaining work. -/
theorem rebuildGo_visit {β : Type} (g : ListPoly → Cmp → β) (t f : β) (onNot : β → β)
    (onAnd onOr onIff : β → β → β) (d : β) :
    ∀ (φ : Formula) (todo : List Build) (rs : List β),
      rebuildGo g t f onNot onAnd onOr onIff d (.visit φ :: todo) rs =
        rebuildGo g t f onNot onAnd onOr onIff d todo (rebuild g t f onNot onAnd onOr onIff φ :: rs)
  | .atom _ _, _, _ | .tt, _, _ | .ff, _, _ => by rw [rebuildGo]; rfl
  | .not p, todo, rs => by
    rw [rebuildGo, rebuildGo_visit g t f onNot onAnd onOr onIff d p, rebuildGo]; rfl
  | .and p q, todo, rs => by
    rw [rebuildGo, rebuildGo_visit g t f onNot onAnd onOr onIff d p,
      rebuildGo_visit g t f onNot onAnd onOr onIff d q, rebuildGo]; rfl
  | .or p q, todo, rs => by
    rw [rebuildGo, rebuildGo_visit g t f onNot onAnd onOr onIff d p,
      rebuildGo_visit g t f onNot onAnd onOr onIff d q, rebuildGo]; rfl
  | .iff p q, todo, rs => by
    rw [rebuildGo, rebuildGo_visit g t f onNot onAnd onOr onIff d p,
      rebuildGo_visit g t f onNot onAnd onOr onIff d q, rebuildGo]; rfl

/-- `rebuildGo` started on the single item `.visit φ` with no results computes the `rebuild`
of `φ`. -/
theorem rebuildGo_single {β : Type} (g : ListPoly → Cmp → β) (t f : β) (onNot : β → β)
    (onAnd onOr onIff : β → β → β) (d : β) (φ : Formula) :
    rebuildGo g t f onNot onAnd onOr onIff d [.visit φ] [] = rebuild g t f onNot onAnd onOr onIff φ := by
  rw [rebuildGo_visit, rebuildGo]

/-- `normalizeAtoms` is `rebuild` with atoms mapped to their normalized atoms and every
connective rebuilt unchanged. -/
theorem normalizeAtoms_eq_rebuild (φ : Formula) :
    normalizeAtoms φ =
      rebuild (fun p c => .atom (MvPoly.Kernel.normalize p) c) .tt .ff .not .and .or .iff φ := by
  induction φ <;> simp only [normalizeAtoms, rebuild, *]

/-- `normalizeAtoms`, recursing natively to depth `k` and rebuilding the subformulas below it
with `rebuildGo` (`normalizeCut_eq`). -/
def normalizeCut : Nat → @& Formula → Formula
  | 0, φ => rebuildGo (fun p c => .atom (MvPoly.Kernel.normalize p) c) .tt .ff .not .and .or .iff .tt
      [.visit φ] []
  | _ + 1, .atom p c => .atom (MvPoly.Kernel.normalize p) c
  | _ + 1, .tt => .tt
  | _ + 1, .ff => .ff
  | k + 1, .not p => .not (normalizeCut k p)
  | k + 1, .and p q => .and (normalizeCut k p) (normalizeCut k q)
  | k + 1, .or p q => .or (normalizeCut k p) (normalizeCut k q)
  | k + 1, .iff p q => .iff (normalizeCut k p) (normalizeCut k q)

/-- For every cutoff `k`, `normalizeCut k φ` is `normalizeAtoms φ`: `φ` with each atom polynomial
normalized and its comparisons, constants, and connectives unchanged. -/
theorem normalizeCut_eq : ∀ (k : Nat) (φ : Formula), normalizeCut k φ = normalizeAtoms φ
  | 0, φ => by rw [normalizeCut, rebuildGo_single, normalizeAtoms_eq_rebuild]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not p => by simp only [normalizeCut, normalizeAtoms, normalizeCut_eq k p]
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => by
    simp only [normalizeCut, normalizeAtoms, normalizeCut_eq k p, normalizeCut_eq k q]

/-- `normalizeAtoms` at bounded native stack (`normalizeAtoms_eq_normalizeAtomsImpl`). -/
@[inline] def normalizeAtomsImpl (φ : Formula) : Formula := normalizeCut 64 φ

/-- `normalizeAtomsImpl φ`, like `normalizeAtoms φ`, normalizes each atom polynomial of `φ` and
leaves its comparisons, constants, and connectives unchanged. -/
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
  | .iff p q =>
    let a := signEval σ p
    let b := signEval σ q
    (!a || b) && (!b || a)

/-- A connective of `signGo` waiting for the value of its first operand. -/
inductive SignFrame where
  | not
  | and (q : Formula)
  | or (q : Formula)
  /-- A biconditional waiting for the value of its first operand. -/
  | iff (q : Formula)
  /-- A biconditional whose first operand has the value `v`, waiting for its second. -/
  | iffRight (v : Bool)

/-- A bound on the steps `signGo` takes for one pending connective. -/
noncomputable def SignFrame.cost : SignFrame → Nat
  | .not | .iffRight _ => 1
  | .and q | .or q => 4 * sizeOf q + 2
  | .iff q => 4 * sizeOf q + 3

/-- A bound on the steps `signGo` takes from its current state. -/
noncomputable def signCost : Formula ⊕ Bool → Nat
  | .inl φ => 4 * sizeOf φ + 1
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
  | .inl (.iff p q), k => signGo σ (.inl p) (.iff q :: k)
  | .inr v, [] => v
  | .inr v, .not :: k => signGo σ (.inr !v) k
  | .inr v, .and q :: k => if v then signGo σ (.inl q) k else signGo σ (.inr false) k
  | .inr v, .or q :: k => if v then signGo σ (.inr true) k else signGo σ (.inl q) k
  | .inr v, .iff q :: k => signGo σ (.inl q) (.iffRight v :: k)
  | .inr w, .iffRight v :: k => signGo σ (.inr ((!v || w) && (!w || v))) k
termination_by s k => signCost s + (k.map SignFrame.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals simp [signCost, SignFrame.cost]
  all_goals omega

/-- Running `signGo` on `.inl φ` is returning `signEval σ φ` to the pending connectives. -/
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
  | .iff p q, k => by
    rw [signGo, signGo_inl σ p, signGo, signGo_inl σ q, signGo]
    rfl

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
  | k + 1, .iff p q =>
    let a := signCut σ k p
    let b := signCut σ k q
    (!a || b) && (!b || a)

/-- For every cutoff `k`, `signCut σ k φ` is `signEval σ φ`: both evaluate the formula by applying
each atom's comparison to its supplied integer `σ p` and zero. -/
theorem signCut_eq (σ : ListPoly → Int) :
    ∀ (k : Nat) (φ : Formula), signCut σ k φ = signEval σ φ
  | 0, φ => by rw [signCut, signGo_inl, signGo]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => rfl
  | k + 1, .not p => by simp only [signCut, signEval, signCut_eq σ k p]
  | k + 1, .and p q | k + 1, .or p q => by
    simp only [signCut, signEval, signCut_eq σ k p, signCut_eq σ (k + 1) q]
  | k + 1, .iff p q => by
    simp only [signCut, signEval, signCut_eq σ k p, signCut_eq σ k q]

/-- `signEval` at bounded native stack (`signEval_eq_signEvalImpl`). -/
@[inline] def signEvalImpl (σ : ListPoly → Int) (φ : Formula) : Bool := signCut σ 64 φ

/-- `signEvalImpl σ φ` is `signEval σ φ`: both evaluate the formula by applying each atom's
comparison to its supplied integer `σ p` and zero. -/
@[csimp] theorem signEval_eq_signEvalImpl : @signEval = @signEvalImpl := by
  funext σ φ; exact (signCut_eq σ 64 φ).symm

/-- Remove repeated polynomials, keeping last occurrences in order: each entry is compared
with the distinct entries after it, `O(m²)` comparisons for `m` entries. `dedup` reduces
to it on short lists. -/
def dedupScan : List ListPoly → List ListPoly
  | [] => []
  | a :: as => let r := dedupScan as; if a ∈ r then r else a :: r

/-- `dedupScan l` has the same members as `l`. -/
theorem mem_dedupScan {a : ListPoly} {l : List ListPoly} : a ∈ dedupScan l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupScan]
  | cons b bs ih =>
    simp only [dedupScan]
    split
    · rename_i h
      constructor
      · intro ha; exact List.mem_cons_of_mem _ (ih.mp ha)
      · intro ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact h
        · exact ih.mpr ha
    · simp [ih]

/-- `dedupScan` with the entries already kept in a hash set beside the list. -/
def dedupAux (l : List ListPoly) : List ListPoly × Std.HashSet ListPoly :=
  l.foldr (fun a rs => if rs.2.contains a then rs else (a :: rs.1, rs.2.insert a)) ([], ∅)


/-- `dedup` by hash-set membership: each entry is hashed and looked up, and inserted when
new. For keys of bounded size and well-distributed hashes this is expected amortized
constant time per entry (resizing rehashes the kept entries), against `dedupScan`'s
comparisons with every kept entry. Lists of at most two entries skip
the hash set, whose allocation costs more than their one comparison. -/
def dedupImpl (ps : List ListPoly) : List ListPoly :=
  match ps with
  | [] | [_] | [_, _] => dedupScan ps
  | _ => (dedupAux ps).1

/-- The list of `dedupAux l` is `dedupScan l`, and its hash set contains exactly the members
of `dedupScan l`. -/
theorem dedupAux_spec : ∀ l : List ListPoly,
    (dedupAux l).1 = dedupScan l ∧ ∀ x, (dedupAux l).2.contains x = decide (x ∈ dedupScan l)
  | [] => by simp [dedupAux, dedupScan]
  | a :: as => by
    obtain ⟨h1, h2⟩ := dedupAux_spec as
    have e : dedupAux (a :: as) = if (dedupAux as).2.contains a then dedupAux as
        else (a :: (dedupAux as).1, (dedupAux as).2.insert a) := rfl
    have d : dedupScan (a :: as) = if a ∈ dedupScan as then dedupScan as
        else a :: dedupScan as := rfl
    rw [e, d, h2 a]
    by_cases ha : a ∈ dedupScan as
    · simp only [ha, decide_true, ite_true]
      exact ⟨h1, h2⟩
    · simp only [ha, decide_false, Bool.false_eq_true, ite_false]
      refine ⟨by rw [h1], fun x => ?_⟩
      rw [Std.HashSet.contains_insert, h2 x]
      by_cases hx : x = a
      · subst hx; simp
      · simp [List.mem_cons, hx, Ne.symm hx]

/-- Insert `a` before the first entry `b` with `le a b`. -/
def insertLE {α : Type _} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if le a b then a :: b :: bs else b :: insertLE le a bs

/-- If `le a b` fails on every entry of `l₁` and holds on every entry of `l₂`, then
`insertLE le a` places `a` between `l₁` and `l₂`. -/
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

/-- `cmpExps` is the lexicographic order `List.compareLex compare` on exponent vectors. -/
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

/-- `cmp` is a transitive comparison. -/
instance : Std.TransCmp cmp := by
  rw [cmp_eq]; exact inferInstance

/-- `cmp` returns `.eq` only on equal polynomials. -/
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
`dedupScan`; the tree is not rebalanced, so on adversarial orders a path can be as
long as the number of distinct entries. Compiled code runs `distinctImpl`, on a
balanced tree (`distinct_eq_distinctImpl`). -/
noncomputable def distinct (ps : List ListPoly) : List ListPoly :=
  (ps.foldl (fun (t : Tree) p => t.insert p) .leaf).toList []

/-- Strictly increasing in `cmp`. -/
abbrev Sorted (l : List ListPoly) : Prop := l.Pairwise fun a b => cmp a b = .lt

/-- `t.toList acc` is the entries of `t` in order, followed by `acc`. -/
theorem Tree.toList_acc : ∀ (t : Tree) (acc : List ListPoly), t.toList acc = t.toList [] ++ acc
  | .leaf, _ => rfl
  | .node l p r, acc => by
    rw [Tree.toList, Tree.toList, toList_acc l, toList_acc l (p :: r.toList []), toList_acc r]
    simp

/-- The entries of a node are those of its left subtree, then its polynomial, then those of
its right subtree. -/
theorem Tree.toList_node (l : Tree) (p : ListPoly) (r : Tree) :
    (Tree.node l p r).toList [] = l.toList [] ++ p :: r.toList [] := by
  rw [Tree.toList, toList_acc l]

/-- The entries of `t.insert p` are `p` together with the entries of `t`. -/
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

/-- Inserting into a tree whose entries are strictly increasing in `cmp` keeps them strictly
increasing. -/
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

/-- `cmp` is asymmetric: `cmp a b = .lt` excludes `cmp b a = .lt`. -/
theorem cmp_asymm (a b : ListPoly) : cmp a b = .lt → ¬ cmp b a = .lt := by
  intro h h'
  rw [Std.OrientedCmp.gt_iff_lt.mpr h] at h'
  exact nomatch h'

/-- Inserting the entries of `ps` into a tree with strictly increasing entries gives a tree
with strictly increasing entries whose members are those of `ps` and of the original tree. -/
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

/-- Both functions list each distinct polynomial once in `ListPoly.cmp` order. `distinctImpl`
uses a balanced search tree for lists longer than 48. -/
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

/-! # Deduplication by merging -/

namespace DedupMerge

/-- Merge two lists of position-tagged polynomials, each strictly increasing in the
polynomial, keeping of two entries with the same polynomial the one of larger position.
The fuel bounds the combined length. -/
def merge : Nat → List (ListPoly × Nat) → List (ListPoly × Nat) → List (ListPoly × Nat)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys =>
    match ListPoly.cmp x.1 y.1 with
    | .lt => x :: merge n xs (y :: ys)
    | .gt => y :: merge n (x :: xs) ys
    | .eq => (if x.2 ≤ y.2 then y else x) :: merge n xs ys

/-- Merge neighbouring runs. -/
def mergePairs (n : Nat) : List (List (ListPoly × Nat)) → List (List (ListPoly × Nat))
  | a :: b :: rs => merge n a b :: mergePairs n rs
  | [a] => [a]
  | [] => []

/-- Merge the runs pairwise until one is left; the second argument bounds the rounds. -/
def mergeAll (n : Nat) : Nat → List (List (ListPoly × Nat)) → List (ListPoly × Nat)
  | _, [] => []
  | _, [a] => a
  | 0, a :: b :: rs => (a :: b :: rs).flatten
  | k + 1, a :: b :: rs => mergeAll n k (mergePairs n (a :: b :: rs))

/-- The runs of at most two entries that start the merging, neighbours merged directly.
The positions must increase along the list (as in `zipIdx`), which is why the second of two
equal polynomials is the one kept. -/
def pairs : List (ListPoly × Nat) → List (List (ListPoly × Nat))
  | x :: y :: rest =>
    (match ListPoly.cmp x.1 y.1 with
      | .lt => [x, y]
      | .gt => [y, x]
      | .eq => [y]) :: pairs rest
  | [x] => [[x]]
  | [] => []

end DedupMerge

/-- `dedupScan` by merging (`dedupMerge_eq`): the entries, tagged with their positions, are
merged by polynomial, keeping only the last of equal polynomials as they meet, and the
survivors are sorted back by position. Runs never grow past the `d` distinct polynomials,
so for `m` entries this makes `O(m log (d + 1))` polynomial comparisons (still `m - 1` when
`d = 1`), plus `O(d log (d + 1))` position comparisons for the final sort. -/
def dedupMerge (l : List ListPoly) : List ListPoly :=
  (Hex.List.sort (DedupMerge.mergeAll l.length l.length (DedupMerge.pairs l.zipIdx))
    fun a b => decide (a.2 ≤ b.2)).map Prod.fst

/-- Remove repeated polynomials, keeping last occurrences in order. This is the
kernel-reduced form: `dedupScan` on lists of at most 32 entries and `dedupMerge` on longer
ones (`dedup_eq_dedupScan`). Compiled code runs `dedupImpl` instead (`dedup_eq_dedupImpl`).
The length test is a `match` rather than an `if`, which would deepen the elaborator's
recursion under `decide`. -/
noncomputable def dedup (l : List ListPoly) : List ListPoly :=
  match l.drop 32 with
  | [] => dedupScan l
  | _ :: _ => dedupMerge l

namespace DedupMerge

/-- The positions of `l.zipIdx k` are strictly increasing. -/
theorem pairwise_zipIdx : ∀ (l : List ListPoly) (k : Nat),
    (l.zipIdx k).Pairwise (fun a b => a.2 < b.2)
  | [], _ => .nil
  | _ :: l, k => by
    rw [List.zipIdx_cons, List.pairwise_cons]
    exact ⟨fun e he => List.le_snd_of_mem_zipIdx he, pairwise_zipIdx l (k + 1)⟩

/-- Two entries of `l.zipIdx` with the same position are equal. -/
theorem eq_of_mem_zipIdx {l : List ListPoly} {x y : ListPoly × Nat} (hx : x ∈ l.zipIdx)
    (hy : y ∈ l.zipIdx) (e : x.2 = y.2) : x = y := by
  rw [List.mem_zipIdx_iff_getElem?] at hx hy
  rw [e, hy] at hx
  exact Prod.ext (Option.some.inj hx).symm e

/-- `dedupScan` with each kept entry tagged by its position, counted from `k`. -/
def scanIdx (k : Nat) : List ListPoly → List (ListPoly × Nat)
  | [] => []
  | a :: as => if a ∈ as then scanIdx (k + 1) as else (a, k) :: scanIdx (k + 1) as

/-- Dropping the positions from `scanIdx k l` retains the last occurrence of each polynomial of
`l`, in original order. -/
theorem map_scanIdx : ∀ (k : Nat) (l : List ListPoly), (scanIdx k l).map Prod.fst = dedupScan l
  | _, [] => rfl
  | k, a :: as => by
    have d : dedupScan (a :: as) = if a ∈ dedupScan as then dedupScan as
        else a :: dedupScan as := rfl
    rw [d, scanIdx]
    by_cases h : a ∈ as
    · rw [ite_eq_left h, ite_eq_left (mem_dedupScan.mpr h)]
      exact map_scanIdx (k + 1) as
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (mem_dedupScan.mp h')), List.map_cons,
        map_scanIdx (k + 1) as]

/-- The entries of `scanIdx k l` are the entries of `l.zipIdx k` of largest position among
those with their polynomial. -/
theorem mem_scanIdx : ∀ (k : Nat) (l : List ListPoly) (e : ListPoly × Nat),
    e ∈ scanIdx k l ↔ e ∈ l.zipIdx k ∧ ∀ e' ∈ l.zipIdx k, e'.1 = e.1 → e'.2 ≤ e.2
  | _, [], e => by simp [scanIdx]
  | k, a :: as, e => by
    have tail : a ∈ as ↔ ∃ e' ∈ as.zipIdx (k + 1), e'.1 = a := by
      conv => lhs; rw [← List.zipIdx_map_fst (k + 1) as]
      exact List.mem_map
    have ih := mem_scanIdx (k + 1) as e
    rw [scanIdx, List.zipIdx_cons]
    split
    · rename_i ha
      rw [ih]
      constructor
      · rintro ⟨he, hall⟩
        refine ⟨.tail _ he, fun e' he' hee => ?_⟩
        rcases List.mem_cons.mp he' with rfl | he'
        · exact Nat.le_of_lt (List.le_snd_of_mem_zipIdx he)
        · exact hall e' he' hee
      · rintro ⟨he, hall⟩
        rcases List.mem_cons.mp he with rfl | he
        · obtain ⟨e', he', hee⟩ := tail.mp ha
          have h₁ : e'.2 ≤ k := hall e' (.tail _ he') hee
          have h₂ : k + 1 ≤ e'.2 := List.le_snd_of_mem_zipIdx he'
          omega
        · exact ⟨he, fun e' he' => hall e' (.tail _ he')⟩
    · rename_i ha
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨he, hall⟩)
        · refine ⟨.head _, fun e' he' hee => ?_⟩
          rcases List.mem_cons.mp he' with rfl | he'
          · exact Nat.le_refl _
          · exact absurd (tail.mpr ⟨e', he', hee⟩) ha
        · refine ⟨.tail _ he, fun e' he' hee => ?_⟩
          rcases List.mem_cons.mp he' with rfl | he'
          · exact Nat.le_of_lt (List.le_snd_of_mem_zipIdx he)
          · exact hall e' he' hee
      · rintro ⟨he, hall⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact .inl rfl
        · exact .inr ⟨he, fun e' he' => hall e' (.tail _ he')⟩

/-- The positions of `scanIdx k l` are strictly increasing. -/
theorem pairwise_scanIdx : ∀ (k : Nat) (l : List ListPoly),
    (scanIdx k l).Pairwise (fun a b => a.2 < b.2)
  | _, [] => .nil
  | k, a :: as => by
    rw [scanIdx]
    split
    · exact pairwise_scanIdx (k + 1) as
    · refine List.pairwise_cons.mpr ⟨fun e he => ?_, pairwise_scanIdx (k + 1) as⟩
      exact List.le_snd_of_mem_zipIdx ((mem_scanIdx (k + 1) as e).mp he).1

/-- Strictly increasing in the polynomial. -/
abbrev Run (r : List (ListPoly × Nat)) : Prop :=
  r.Pairwise fun a b => ListPoly.cmp a.1 b.1 = .lt

/-- An entry of `S` of largest position among those with its polynomial. -/
def IsLast (S : List (ListPoly × Nat)) (e : ListPoly × Nat) : Prop :=
  e ∈ S ∧ ∀ e' ∈ S, e'.1 = e.1 → e'.2 ≤ e.2

/-- If `ListPoly.cmp a b = .gt` then `ListPoly.cmp b a = .lt`. -/
theorem cmp_swap {a b : ListPoly} (h : ListPoly.cmp a b = .gt) : ListPoly.cmp b a = .lt := by
  rw [Std.OrientedCmp.eq_swap (cmp := ListPoly.cmp) (a := b) (b := a), h]; rfl

/-- Two entries of a run with the same polynomial are equal. -/
theorem eq_of_run : ∀ {r : List (ListPoly × Nat)}, Run r →
    ∀ {x y : ListPoly × Nat}, x ∈ r → y ∈ r → x.1 = y.1 → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: r, h, x, y, hx, hy, e => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with hx' | hx' <;> rcases List.mem_cons.mp hy with hy' | hy'
    · rw [hx', hy']
    · subst hx'
      have h := h₁ y hy'
      rw [e, Std.ReflCmp.compare_self (cmp := ListPoly.cmp)] at h
      exact nomatch h
    · subst hy'
      have h := h₁ x hx'
      rw [← e, Std.ReflCmp.compare_self (cmp := ListPoly.cmp)] at h
      exact nomatch h
    · exact eq_of_run h₂ hx' hy' e

/-- Every entry of `merge n xs ys` is an entry of `xs` or of `ys`. -/
theorem mem_merge : ∀ (n : Nat) (xs ys : List (ListPoly × Nat)) (e : ListPoly × Nat),
    e ∈ merge n xs ys → e ∈ xs ∨ e ∈ ys
  | 0, xs, ys, e, h => by rw [merge] at h; exact List.mem_append.mp h
  | _ + 1, [], ys, e, h => by rw [merge] at h; exact .inr h
  | _ + 1, x :: xs, [], e, h => by rw [merge] at h; exact .inl h
  | n + 1, x :: xs, y :: ys, e, h => by
    rw [merge] at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · exact .inl (h ▸ .head _)
      · rcases mem_merge n xs (y :: ys) e h with h | h
        · exact .inl (.tail _ h)
        · exact .inr h
    · rcases List.mem_cons.mp h with h | h
      · exact .inr (h ▸ .head _)
      · rcases mem_merge n (x :: xs) ys e h with h | h
        · exact .inl h
        · exact .inr (.tail _ h)
    · rcases List.mem_cons.mp h with h | h
      · split at h
        · exact .inr (h ▸ .head _)
        · exact .inl (h ▸ .head _)
      · rcases mem_merge n xs ys e h with h | h
        · exact .inl (.tail _ h)
        · exact .inr (.tail _ h)

/-- `merge n xs ys` is no longer than `xs` and `ys` together. -/
theorem length_merge : ∀ (n : Nat) (xs ys : List (ListPoly × Nat)),
    (merge n xs ys).length ≤ xs.length + ys.length
  | 0, xs, ys => by rw [merge, List.length_append]; exact Nat.le_refl _
  | _ + 1, [], ys => by rw [merge]; simp
  | _ + 1, x :: xs, [] => by rw [merge]; simp
  | n + 1, x :: xs, y :: ys => by
    rw [merge]
    split
    · have := length_merge n xs (y :: ys); simp only [List.length_cons] at *; omega
    · have := length_merge n (x :: xs) ys; simp only [List.length_cons] at *; omega
    · have := length_merge n xs ys; simp only [List.length_cons] at *; omega

/-- Merging two runs with fuel at least their combined length gives a run. -/
theorem run_merge : ∀ (n : Nat) (xs ys : List (ListPoly × Nat)), Run xs → Run ys →
    xs.length + ys.length ≤ n → Run (merge n xs ys)
  | 0, xs, ys, _, _, h => by
    rw [List.eq_nil_of_length_eq_zero (l := xs) (by omega),
      List.eq_nil_of_length_eq_zero (l := ys) (by omega)]
    exact .nil
  | _ + 1, [], ys, _, hy, _ => by rw [merge]; exact hy
  | _ + 1, x :: xs, [], hx, _, _ => by rw [merge]; exact hx
  | n + 1, x :: xs, y :: ys, hx, hy, h => by
    simp only [List.length_cons] at h
    obtain ⟨hx₁, hx₂⟩ := List.pairwise_cons.mp hx
    obtain ⟨hy₁, hy₂⟩ := List.pairwise_cons.mp hy
    rw [merge]
    split
    · rename_i hc
      refine List.pairwise_cons.mpr ⟨fun c hc' => ?_,
        run_merge n xs (y :: ys) hx₂ hy (by simp only [List.length_cons]; omega)⟩
      rcases mem_merge n xs (y :: ys) c hc' with h' | h'
      · exact hx₁ c h'
      · rcases List.mem_cons.mp h' with h' | h'
        · exact h' ▸ hc
        · exact Std.TransCmp.lt_trans hc (hy₁ c h')
    · rename_i hc
      have hc := cmp_swap hc
      refine List.pairwise_cons.mpr ⟨fun c hc' => ?_,
        run_merge n (x :: xs) ys hx hy₂ (by simp only [List.length_cons]; omega)⟩
      rcases mem_merge n (x :: xs) ys c hc' with h' | h'
      · rcases List.mem_cons.mp h' with h' | h'
        · exact h' ▸ hc
        · exact Std.TransCmp.lt_trans hc (hx₁ c h')
      · exact hy₁ c h'
    · rename_i hc
      have e : x.1 = y.1 := Std.LawfulEqCmp.eq_of_compare hc
      refine List.pairwise_cons.mpr ⟨fun c hc' => ?_, run_merge n xs ys hx₂ hy₂ (by omega)⟩
      have hk : (if x.2 ≤ y.2 then y else x).1 = x.1 := by split <;> simp [e]
      rw [hk]
      rcases mem_merge n xs ys c hc' with h' | h'
      · exact hx₁ c h'
      · rw [e]; exact hy₁ c h'

/-- For `T` with strictly increasing positions and entries in `S`, `pairs T` consists of runs
with entries in `S`, of total length and number at most the length of `T`, and every last
entry of `S` lying in `T` lies in one of them. -/
theorem pairs_spec {S : List (ListPoly × Nat)} :
    ∀ T : List (ListPoly × Nat), T.Pairwise (fun a b => a.2 < b.2) →
    (∀ e ∈ T, e ∈ S) →
    (∀ r ∈ pairs T, Run r) ∧ (∀ r ∈ pairs T, ∀ e ∈ r, e ∈ S) ∧
      ((pairs T).map List.length).sum ≤ T.length ∧ (pairs T).length ≤ T.length ∧
      ∀ e, IsLast S e → e ∈ T → ∃ r ∈ pairs T, e ∈ r
  | [], _, _ => by simp [pairs]
  | [x], _, hT => by
    simp only [pairs]
    refine ⟨?_, ?_, by simp, by simp, fun e _ he => ⟨[x], .head _, he⟩⟩
    · intro r hr; rw [List.mem_singleton.mp hr]; exact List.pairwise_singleton _ _
    · intro r hr e he; rw [List.mem_singleton.mp hr] at he; exact hT e he
  | x :: y :: rest, hp, hT => by
    obtain ⟨hx, hp'⟩ := List.pairwise_cons.mp hp
    have hxy : x.2 < y.2 := hx y (.head _)
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := pairs_spec rest (List.pairwise_cons.mp hp').2
      (fun e h => hT e (.tail _ (.tail _ h)))
    have hxS := hT x (.head _)
    have hyS := hT y (.tail _ (.head _))
    simp only [pairs]
    -- the first run
    have first : Run (match ListPoly.cmp x.1 y.1 with
        | .lt => [x, y] | .gt => [y, x] | .eq => [y]) ∧
        (∀ e ∈ (match ListPoly.cmp x.1 y.1 with
          | .lt => [x, y] | .gt => [y, x] | .eq => [y]), e ∈ S) ∧
        (match ListPoly.cmp x.1 y.1 with | .lt => [x, y] | .gt => [y, x] | .eq => [y]).length ≤ 2 ∧
        ∀ e, IsLast S e → (e = x ∨ e = y) → e ∈ (match ListPoly.cmp x.1 y.1 with
          | .lt => [x, y] | .gt => [y, x] | .eq => [y]) := by
      split
      · rename_i hc
        refine ⟨List.pairwise_pair.mpr hc, fun e he => ?_, by simp, fun e _ he => ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> assumption
        · rcases he with rfl | rfl <;> simp
      · rename_i hc
        refine ⟨List.pairwise_pair.mpr (cmp_swap hc), fun e he => ?_, by simp, fun e _ he => ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> assumption
        · rcases he with rfl | rfl <;> simp
      · rename_i hc
        refine ⟨List.pairwise_singleton _ _, fun e he => ?_, by simp, fun e hl he => ?_⟩
        · rw [List.mem_singleton.mp he]; exact hyS
        · rcases he with rfl | rfl
          · have := hl.2 y hyS (Std.LawfulEqCmp.eq_of_compare hc).symm
            omega
          · exact .head _
    obtain ⟨f₁, f₂, f₃, f₄⟩ := first
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with hr | hr
      · exact hr ▸ f₁
      · exact h₁ r hr
    · intro r hr e he
      rcases List.mem_cons.mp hr with hr | hr
      · exact f₂ e (hr ▸ he)
      · exact h₂ r hr e he
    · simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · intro e he heT
      rcases List.mem_cons.mp heT with h | heT
      · exact ⟨_, .head _, f₄ e he (.inl h)⟩
      rcases List.mem_cons.mp heT with h | heT
      · exact ⟨_, .head _, f₄ e he (.inr h)⟩
      · obtain ⟨r, hr, her⟩ := h₅ e he heT
        exact ⟨r, .tail _ hr, her⟩

section
variable {S : List (ListPoly × Nat)} (uniq : ∀ a ∈ S, ∀ b ∈ S, a.2 = b.2 → a = b)
include uniq

/-- `merge` keeps every last entry of `S` it is given. -/
theorem last_merge : ∀ (n : Nat) (xs ys : List (ListPoly × Nat)), (∀ e ∈ xs, e ∈ S) →
    (∀ e ∈ ys, e ∈ S) → ∀ e, IsLast S e → e ∈ xs ∨ e ∈ ys → e ∈ merge n xs ys
  | 0, xs, ys, _, _, e, _, h => by rw [merge]; exact List.mem_append.mpr h
  | _ + 1, [], ys, _, _, e, _, h => by
    rw [merge]; rcases h with h | h
    · exact nomatch h
    · exact h
  | _ + 1, x :: xs, [], _, _, e, _, h => by
    rw [merge]; rcases h with h | h
    · exact h
    · exact nomatch h
  | n + 1, x :: xs, y :: ys, hxs, hys, e, he, h => by
    have hxs' : ∀ e ∈ xs, e ∈ S := fun e h => hxs e (.tail _ h)
    have hys' : ∀ e ∈ ys, e ∈ S := fun e h => hys e (.tail _ h)
    rw [merge]
    split
    · rcases h with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact h ▸ .head _
        · exact .tail _ (last_merge n xs (y :: ys) hxs' hys e he (.inl h))
      · exact .tail _ (last_merge n xs (y :: ys) hxs' hys e he (.inr h))
    · rcases h with h | h
      · exact .tail _ (last_merge n (x :: xs) ys hxs hys' e he (.inl h))
      · rcases List.mem_cons.mp h with h | h
        · exact h ▸ .head _
        · exact .tail _ (last_merge n (x :: xs) ys hxs hys' e he (.inr h))
    · rename_i hc
      have exy : x.1 = y.1 := Std.LawfulEqCmp.eq_of_compare hc
      have hxS := hxs x (.head _)
      have hyS := hys y (.head _)
      rcases h with h | h
      · rcases List.mem_cons.mp h with h | h
        · subst h
          refine List.mem_cons.mpr (.inl ?_)
          split
          · rename_i hle
            have := he.2 y hyS exy.symm
            exact uniq _ hxS _ hyS (by omega)
          · rfl
        · exact .tail _ (last_merge n xs ys hxs' hys' e he (.inl h))
      · rcases List.mem_cons.mp h with h | h
        · subst h
          refine List.mem_cons.mpr (.inl ?_)
          split
          · rfl
          · rename_i hle
            exact absurd (he.2 x hxS exy) hle
        · exact .tail _ (last_merge n xs ys hxs' hys' e he (.inr h))

/-- For runs with entries in `S` and total length at most `n`, `mergePairs n` gives runs with
entries in `S`, no greater total length, and half as many (rounded up), and every last entry
of `S` in an input run lies in an output run. -/
theorem mergePairs_spec (n : Nat) : ∀ rs : List (List (ListPoly × Nat)),
    (∀ r ∈ rs, Run r) → (∀ r ∈ rs, ∀ e ∈ r, e ∈ S) → (rs.map List.length).sum ≤ n →
    (∀ r ∈ mergePairs n rs, Run r) ∧ (∀ r ∈ mergePairs n rs, ∀ e ∈ r, e ∈ S) ∧
      ((mergePairs n rs).map List.length).sum ≤ (rs.map List.length).sum ∧
      (∀ e, IsLast S e → ∀ r ∈ rs, e ∈ r → ∃ r' ∈ mergePairs n rs, e ∈ r') ∧
      (mergePairs n rs).length = (rs.length + 1) / 2
  | [], _, _, _ => by simp [mergePairs]
  | [a], hr, hs, _ => by
    simp only [mergePairs]
    exact ⟨hr, hs, Nat.le_refl _, fun e _ r hr he => ⟨r, hr, he⟩, by simp⟩
  | a :: b :: rs, hr, hs, hsum => by
    simp only [List.map_cons, List.sum_cons] at hsum
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := mergePairs_spec n rs (fun r h => hr r (.tail _ (.tail _ h)))
      (fun r h => hs r (.tail _ (.tail _ h))) (by omega)
    have ha := hs a (.head _)
    have hb := hs b (.tail _ (.head _))
    simp only [mergePairs]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r hr'
      rcases List.mem_cons.mp hr' with hr' | hr'
      · exact hr' ▸ run_merge n a b (hr a (.head _)) (hr b (.tail _ (.head _))) (by omega)
      · exact h₁ r hr'
    · intro r hr' e he
      rcases List.mem_cons.mp hr' with hr' | hr'
      · subst hr'
        rcases mem_merge n a b e he with h | h
        · exact ha e h
        · exact hb e h
      · exact h₂ r hr' e he
    · simp only [List.map_cons, List.sum_cons]
      have := length_merge n a b
      omega
    · intro e he r hr' her
      rcases List.mem_cons.mp hr' with hr' | hr'
      · exact ⟨_, .head _, last_merge uniq n a b ha hb e he (.inl (hr' ▸ her))⟩
      rcases List.mem_cons.mp hr' with hr' | hr'
      · exact ⟨_, .head _, last_merge uniq n a b ha hb e he (.inr (hr' ▸ her))⟩
      · obtain ⟨r', hr'', her'⟩ := h₄ e he r hr' her
        exact ⟨r', .tail _ hr'', her'⟩
    · simp only [List.length_cons, h₅]
      omega

/-- For at most `k + 1` runs with entries in `S` and total length at most `n`, which together
contain every last entry of `S`, `mergeAll n k` gives a single run with entries in `S`
containing every last entry of `S`. -/
theorem mergeAll_spec (n : Nat) : ∀ (k : Nat) (rs : List (List (ListPoly × Nat))),
    (∀ r ∈ rs, Run r) → (∀ r ∈ rs, ∀ e ∈ r, e ∈ S) → (rs.map List.length).sum ≤ n →
    rs.length ≤ k + 1 → (∀ e, IsLast S e → ∃ r ∈ rs, e ∈ r) →
    Run (mergeAll n k rs) ∧ (∀ e ∈ mergeAll n k rs, e ∈ S) ∧
      ∀ e, IsLast S e → e ∈ mergeAll n k rs
  | _, [], _, _, _, _, hl => by
    rw [mergeAll]
    refine ⟨.nil, by simp, fun e he => ?_⟩
    obtain ⟨r, hr, _⟩ := hl e he
    simp at hr
  | _, [a], hr, hs, _, _, hl => by
    rw [mergeAll]
    refine ⟨hr a (.head _), hs a (.head _), fun e he => ?_⟩
    obtain ⟨r, hr', her⟩ := hl e he
    rw [List.mem_singleton.mp hr'] at her
    exact her
  | 0, a :: b :: rs, _, _, _, hlen, _ => by simp only [List.length_cons] at hlen; omega
  | k + 1, a :: b :: rs, hr, hs, hsum, hlen, hl => by
    rw [mergeAll]
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := mergePairs_spec uniq n (a :: b :: rs) hr hs hsum
    refine mergeAll_spec n k _ h₁ h₂ (by omega) ?_ fun e he => ?_
    · rw [h₅]; simp only [List.length_cons] at hlen ⊢; omega
    · obtain ⟨r, hr', her⟩ := hl e he
      exact h₄ e he r hr' her

end

end DedupMerge

open DedupMerge in
/-- `dedupMerge l`, like `dedupScan l`, keeps the last occurrence of each polynomial of `l`, in
their original order. -/
theorem dedupMerge_eq (l : List ListPoly) : dedupMerge l = dedupScan l := by
  have uniq : ∀ a ∈ l.zipIdx, ∀ b ∈ l.zipIdx, a.2 = b.2 → a = b :=
    fun _ ha _ hb e => eq_of_mem_zipIdx ha hb e
  have hn : l.zipIdx.length = l.length := List.length_zipIdx
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := pairs_spec (S := l.zipIdx) l.zipIdx (pairwise_zipIdx l 0)
    (fun _ h => h)
  obtain ⟨r₁, r₂, r₃⟩ := mergeAll_spec uniq l.length l.length (pairs l.zipIdx) p₁ p₂
    (by omega) (by omega) (fun e he => p₅ e he he.1)
  rw [← map_scanIdx 0 l, dedupMerge]
  simp only [Hex.List.sort_eq]
  congr 1
  revert r₁ r₂ r₃
  generalize mergeAll l.length l.length (pairs l.zipIdx) = R
  intro r₁ r₂ r₃
  have memR : ∀ x, x ∈ R ↔ x ∈ scanIdx 0 l := by
    intro x
    rw [mem_scanIdx]
    constructor
    · intro hx
      have hxS := r₂ x hx
      have hxl : x.1 ∈ dedupScan l := by
        rw [mem_dedupScan, ← List.zipIdx_map_fst 0 l]
        exact List.mem_map_of_mem hxS
      rw [← map_scanIdx 0 l] at hxl
      obtain ⟨e, he, hex⟩ := List.mem_map.mp hxl
      have hlast : IsLast l.zipIdx e := (mem_scanIdx 0 l e).mp he
      have hxe : x = e := eq_of_run r₁ hx (r₃ e hlast) hex.symm
      exact hxe ▸ hlast
    · intro hx
      exact r₃ x hx
  have nR : R.Nodup := r₁.imp fun h e => by
    subst e
    rw [Std.ReflCmp.compare_self (cmp := ListPoly.cmp)] at h
    exact nomatch h
  have pt := List.mergeSort_perm R (fun a b => decide (a.2 ≤ b.2))
  have nt := pt.nodup_iff.mpr nR
  have st := ((List.pairwise_mergeSort
    (fun a b c h₁ h₂ => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) R).and nt)
  revert pt st
  generalize R.mergeSort (fun a b => decide (a.2 ≤ b.2)) = t
  intro pt st
  have memz : ∀ x, x ∈ t → x ∈ l.zipIdx := fun x hx => r₂ x (pt.mem_iff.mp hx)
  have st' : t.Pairwise (fun a b => a.2 < b.2) := by
    refine st.imp_of_mem ?_
    intro a b ha hb h
    obtain ⟨h₁, h₂⟩ := h
    simp only [decide_eq_true_eq] at h₁
    have : a.2 ≠ b.2 := fun e => h₂ (eq_of_mem_zipIdx (memz a ha) (memz b hb) e)
    omega
  apply ListPoly.eq_of_pairwise (fun a b h h' => Nat.lt_asymm h h') st' (pairwise_scanIdx 0 l)
  intro x
  exact pt.mem_iff.trans (memR x)

/-- `dedup l`, like `dedupScan l`, keeps the last occurrence of each polynomial of `l`, in their
original order. -/
theorem dedup_eq_dedupScan (l : List ListPoly) : dedup l = dedupScan l := by
  unfold dedup
  split
  · rfl
  · exact dedupMerge_eq l

/-- `dedup l` has the same members as `l`. -/
theorem mem_dedup {a : ListPoly} {l : List ListPoly} : a ∈ dedup l ↔ a ∈ l := by
  rw [dedup_eq_dedupScan, mem_dedupScan]

/-- `dedupImpl l`, like `dedup l`, keeps the last occurrence of each polynomial of `l`, in their
original order. -/
@[csimp] theorem dedup_eq_dedupImpl : @dedup = @dedupImpl := by
  funext l
  rw [dedup_eq_dedupScan]
  match l with
  | [] | [_] | [_, _] => rfl
  | _ :: _ :: _ :: _ => exact (dedupAux_spec _).1.symm

namespace Formula

/-- The position of a comparison in a fixed order. -/
def cmpRank : Cmp → Nat
  | .eq => 0 | .ne => 1 | .lt => 2 | .le => 3 | .gt => 4 | .ge => 5

/-- The position of a formula's constructor in a fixed order. -/
def ctorRank : Formula → Nat
  | .atom .. => 0 | .tt => 1 | .ff => 2 | .not _ => 3 | .and .. => 4 | .or .. => 5
  | .iff .. => 6

/-- A lexicographic total order on formulas: constructors, then their fields. -/
def cmp : Formula → Formula → Ordering
  | .atom p c, .atom q d => (ListPoly.cmp p q).then (compare (cmpRank c) (cmpRank d))
  | .not p, .not q => cmp p q
  | .and p q, .and r s => (cmp p r).then (cmp q s)
  | .or p q, .or r s => (cmp p r).then (cmp q s)
  | .iff p q, .iff r s => (cmp p r).then (cmp q s)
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
  | (.iff p q, .iff r s) :: rest => cmpGo ((p, r) :: (q, s) :: rest)
  | (φ, ψ) :: rest => (compare (ctorRank φ) (ctorRank ψ)).then (cmpGo rest)
termination_by l => (l.map fun x => sizeOf x.1).sum
decreasing_by
  all_goals (simp_wf; (try simp only [List.map_cons, List.sum_cons]))
  all_goals (first | omega | (have := sizeOf_pos φ; omega) | (have := sizeOf_pos (.atom p c); omega))

/-- `cmpGo` on a list headed by `(φ, ψ)` is `cmp φ ψ` followed, on `.eq`, by `cmpGo` on the
rest. -/
theorem cmpGo_cons (φ : Formula) :
    ∀ (ψ : Formula) (rest : List (Formula × Formula)), cmpGo ((φ, ψ) :: rest) = (cmp φ ψ).then (cmpGo rest) := by
  induction φ with
  | atom p c => intro ψ rest; cases ψ <;> simp [cmpGo, cmp, Ordering.then_assoc, ctorRank]
  | tt | ff => intro ψ rest; cases ψ <;> simp [cmpGo, cmp, ctorRank]
  | not p ih => intro ψ rest; cases ψ <;> simp [cmpGo, cmp, ih, ctorRank]
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    intro ψ rest; cases ψ <;> simp [cmpGo, cmp, ihp, ihq, Ordering.then_assoc, ctorRank]

/-- `cmp`, recursing natively to depth `k` and comparing the subformulas below it with
`cmpGo` (`cmpCut_eq`). -/
def cmpCut : Nat → @& Formula → @& Formula → Ordering
  | 0, φ, ψ => cmpGo [(φ, ψ)]
  | _ + 1, .atom p c, .atom q d => (ListPoly.cmp p q).then (compare (cmpRank c) (cmpRank d))
  | k + 1, .not p, .not q => cmpCut k p q
  | k + 1, .and p q, .and r s => (cmpCut k p r).then (cmpCut k q s)
  | k + 1, .or p q, .or r s => (cmpCut k p r).then (cmpCut k q s)
  | k + 1, .iff p q, .iff r s => (cmpCut k p r).then (cmpCut k q s)
  | _ + 1, φ, ψ => compare (ctorRank φ) (ctorRank ψ)

/-- For every cutoff `k`, `cmpCut k φ ψ` is `cmp φ ψ`, the structural comparison of `φ` and `ψ`:
constructors first, then their fields. -/
theorem cmpCut_eq (k : Nat) : ∀ (φ ψ : Formula), cmpCut k φ ψ = cmp φ ψ := by
  induction k with
  | zero => intro φ ψ; rw [cmpCut, cmpGo_cons, cmpGo]; cases cmp φ ψ <;> rfl
  | succ k ih => intro φ ψ; cases φ <;> cases ψ <;> simp [cmpCut, cmp, ih]

/-- `cmp` at bounded native stack (`cmp_eq_cmpImpl`). -/
@[inline] def cmpImpl (φ ψ : Formula) : Ordering := cmpCut 64 φ ψ

/-- `cmpImpl φ ψ`, like `cmp φ ψ`, is the structural comparison of `φ` and `ψ`: constructors
first, then their fields. -/
@[csimp] theorem cmp_eq_cmpImpl : @cmp = @cmpImpl := by
  funext φ ψ; exact (cmpCut_eq 64 φ ψ).symm

/-- A token of `encode`: a rank and a polynomial. -/
abbrev Token := Nat × ListPoly

/-- Tokens compared by rank and then polynomial. -/
def tokCmp : Token → Token → Ordering :=
  compareLex (fun a b => compare a.1 b.1) (fun a b => ListPoly.cmp a.2 b.2)

/-- `tokCmp` is a transitive comparison. -/
instance : Std.TransCmp tokCmp :=
  letI : Std.TransCmp (fun a b : Token => compare a.1 b.1) :=
    { eq_swap := fun {a b} => Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
        (a := a.1) (b := b.1)
      isLE_trans := fun {a b c} => Std.TransCmp.isLE_trans
        (cmp := (compare : Nat → Nat → Ordering)) (a := a.1) (b := b.1) (c := c.1) }
  letI : Std.TransCmp (fun a b : Token => ListPoly.cmp a.2 b.2) :=
    { eq_swap := fun {a b} => Std.OrientedCmp.eq_swap (cmp := ListPoly.cmp) (a := a.2)
        (b := b.2)
      isLE_trans := fun {a b c} => Std.TransCmp.isLE_trans (cmp := ListPoly.cmp)
        (a := a.2) (b := b.2) (c := c.2) }
  inferInstanceAs (Std.TransCmp (compareLex _ _))

/-- The preorder token sequence of a formula: each constructor is its `ctorRank`, an atom
adds its polynomial and the `cmpRank` of its comparison. Lexicographic comparison of the
sequences by `tokCmp` agrees with `cmp` (`cmp_eq_encode`). -/
def encode : Formula → List Token
  | .atom p c => [(ctorRank (.atom p c), p), (cmpRank c, [])]
  | .tt => [(ctorRank .tt, [])]
  | .ff => [(ctorRank .ff, [])]
  | .not p => (ctorRank (.not p), []) :: encode p
  | .and p q => (ctorRank (.and p q), []) :: (encode p ++ encode q)
  | .or p q => (ctorRank (.or p q), []) :: (encode p ++ encode q)
  | .iff p q => (ctorRank (.iff p q), []) :: (encode p ++ encode q)

/-- Lexicographically comparing `encode φ ++ x` with `encode ψ ++ y` is `cmp φ ψ` followed, on
`.eq`, by the comparison of `x` with `y`. -/
theorem compareLex_encode (φ : Formula) : ∀ (ψ : Formula) (x y : List Token),
    List.compareLex tokCmp (encode φ ++ x) (encode ψ ++ y) =
      (cmp φ ψ).then (List.compareLex tokCmp x y) := by
  induction φ with
  | atom | tt | ff =>
    intro ψ x y
    cases ψ <;> simp only [encode, cmp, List.cons_append, List.nil_append,
      List.compareLex_cons_cons] <;>
      simp [tokCmp, compareLex, Nat.compare_eq_ite_lt, ctorRank, ListPoly.cmp,
        Ordering.then_assoc]
  | not p ih =>
    intro ψ x y
    cases ψ <;> simp only [encode, cmp, List.cons_append, List.nil_append,
      List.compareLex_cons_cons, ih] <;>
      simp [tokCmp, compareLex, Nat.compare_eq_ite_lt, ctorRank, ListPoly.cmp]
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    intro ψ x y
    cases ψ <;> simp only [encode, cmp, List.cons_append, List.nil_append, List.append_assoc,
      List.compareLex_cons_cons, ihp, ihq] <;>
      simp [tokCmp, compareLex, Nat.compare_eq_ite_lt, ctorRank, ListPoly.cmp,
        Ordering.then_assoc]

/-- `cmp φ ψ` is the lexicographic comparison of `encode φ` and `encode ψ` by `tokCmp`. -/
theorem cmp_eq_encode (φ ψ : Formula) : cmp φ ψ = List.compareLex tokCmp (encode φ) (encode ψ) := by
  have h := compareLex_encode φ ψ [] []
  simp only [List.append_nil] at h
  rw [h]
  cases cmp φ ψ <;> rfl

/-- `cmp` is a transitive comparison of formulas. -/
instance : Std.TransCmp cmp where
  eq_swap {a b} := by
    rw [cmp_eq_encode, cmp_eq_encode]; exact Std.OrientedCmp.eq_swap
  isLE_trans {a b c} h₁ h₂ := by
    rw [cmp_eq_encode] at *; exact Std.TransCmp.isLE_trans h₁ h₂

/-- Formulas that `cmp` reports as `.eq` are equal. -/
theorem eq_of_cmp : ∀ {φ ψ : Formula}, cmp φ ψ = .eq → φ = ψ := by
  intro φ
  induction φ with
  | atom p c =>
    intro ψ h
    cases ψ with
    | atom q d =>
      simp only [cmp, Ordering.then_eq_eq] at h
      obtain ⟨h₁, h₂⟩ := h
      rw [Std.LawfulEqCmp.eq_of_compare h₁]
      cases c <;> cases d <;> simp_all [cmpRank]
    | _ => simp [cmp, ctorRank] at h
  | tt | ff => intro ψ h; cases ψ <;> simp_all [cmp, ctorRank]
  | not p ih =>
    intro ψ h
    cases ψ <;> simp_all [cmp, ctorRank]
    exact ih h
  | and p q ihp ihq =>
    intro ψ h
    cases ψ with
    | and r s =>
      simp only [cmp, Ordering.then_eq_eq] at h
      rw [ihp h.1, ihq h.2]
    | _ => simp [cmp, ctorRank] at h
  | or p q ihp ihq =>
    intro ψ h
    cases ψ with
    | or r s =>
      simp only [cmp, Ordering.then_eq_eq] at h
      rw [ihp h.1, ihq h.2]
    | _ => simp [cmp, ctorRank] at h
  | iff p q ihp ihq =>
    intro ψ h
    cases ψ with
    | iff r s =>
      simp only [cmp, Ordering.then_eq_eq] at h
      rw [ihp h.1, ihq h.2]
    | _ => simp [cmp, ctorRank] at h

/-- `cmp` returns `.eq` exactly on equal formulas. -/
instance : Std.LawfulEqCmp cmp where
  compare_self {a} := by rw [cmp_eq_encode]; exact Std.ReflCmp.compare_self
  eq_of_compare h := eq_of_cmp h

/-- Equality of the two formulas of each pair of `l`, with the pending pairs held on the list,
so that compiled code runs at constant native stack (`eqvGo_cons`). -/
def eqvGo : List (Formula × Formula) → Bool
  | [] => true
  | (.atom p c, .atom q d) :: rest => (decide (p = q) && decide (c = d)) && eqvGo rest
  | (.tt, .tt) :: rest | (.ff, .ff) :: rest => eqvGo rest
  | (.not p, .not q) :: rest => eqvGo ((p, q) :: rest)
  | (.and p q, .and r s) :: rest => eqvGo ((p, r) :: (q, s) :: rest)
  | (.or p q, .or r s) :: rest => eqvGo ((p, r) :: (q, s) :: rest)
  | (.iff p q, .iff r s) :: rest => eqvGo ((p, r) :: (q, s) :: rest)
  | _ :: _ => false
termination_by l => (l.map fun x => sizeOf x.1).sum
decreasing_by
  all_goals (simp_wf; (try simp only [List.map_cons, List.sum_cons]))
  all_goals omega

/-- `eqvGo` on a list headed by `(φ, ψ)` is `φ = ψ` conjoined with `eqvGo` on the rest. -/
theorem eqvGo_cons (φ : Formula) :
    ∀ (ψ : Formula) (rest : List (Formula × Formula)),
      eqvGo ((φ, ψ) :: rest) = (decide (φ = ψ) && eqvGo rest) := by
  induction φ with
  | atom p c => intro ψ rest; cases ψ <;> simp [eqvGo, Bool.and_assoc]
  | tt | ff => intro ψ rest; cases ψ <;> simp [eqvGo]
  | not p ih => intro ψ rest; cases ψ <;> simp [eqvGo, ih]
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    intro ψ rest; cases ψ <;> simp [eqvGo, ihp, ihq, Bool.and_assoc]

/-- `eqv`, recursing natively to depth `k` and comparing the subformulas below it with
`eqvGo` (`eqvCut_eq`). -/
def eqvCut : Nat → @& Formula → @& Formula → Bool
  | 0, φ, ψ => eqvGo [(φ, ψ)]
  | _ + 1, .atom p c, .atom q d => decide (p = q) && decide (c = d)
  | _ + 1, .tt, .tt | _ + 1, .ff, .ff => true
  | k + 1, .not p, .not q => eqvCut k p q
  | k + 1, .and p q, .and r s | k + 1, .or p q, .or r s | k + 1, .iff p q, .iff r s =>
    eqvCut k p r && eqvCut k q s
  | _ + 1, _, _ => false

/-- `eqvCut k φ ψ` decides `φ = ψ` for every cutoff `k`. -/
theorem eqvCut_eq (k : Nat) : ∀ (φ ψ : Formula), eqvCut k φ ψ = decide (φ = ψ) := by
  induction k with
  | zero => intro φ ψ; rw [eqvCut, eqvGo_cons, eqvGo, Bool.and_true]
  | succ k ih => intro φ ψ; cases φ <;> cases ψ <;> simp [eqvCut, ih]

/-- Equality of formulas at bounded native stack, unlike the derived `BEq`, which recurses
natively along both formulas. -/
def eqv (φ ψ : Formula) : Bool := eqvCut 64 φ ψ

/-- `eqv φ ψ` holds exactly when `φ = ψ`. -/
theorem eqv_iff {φ ψ : Formula} : eqv φ ψ = true ↔ φ = ψ := by
  rw [eqv, eqvCut_eq, decide_eq_true_iff]

/-- `eqv` agrees with the derived `BEq` on formulas. -/
theorem eqv_eq_beq (φ ψ : Formula) : eqv φ ψ = (φ == ψ) := by
  rw [Bool.eq_iff_iff, eqv_iff, beq_iff_eq]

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
