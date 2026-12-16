/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvPoly.Structural
public import HexMvPoly.Recursive
public import HexMvPoly.Query
public import Init.GrindInstances.Ring.Rat

@[expose] public section

/-! Polynomial comparisons and formulas with explicit finite coordinate sets. -/

namespace Hex.RealFormula

/-- Integer polynomials in the fixed lexicographic monomial order. -/
abbrev Poly (n : Nat) := MvPoly n Int Mono.lex

/-- Comparison with zero. -/
inductive Cmp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- Logical complement, including the boundary point. -/
def Cmp.complement : Cmp → Cmp
  | .eq => .ne | .ne => .eq | .lt => .ge
  | .le => .gt | .gt => .le | .ge => .lt

/-- An exact rational comparison. -/
def Cmp.evalRat (c : Cmp) (x : Rat) : Bool :=
  match c with
  | .eq => x == 0 | .ne => x != 0
  | .lt => x < 0 | .le => x ≤ 0 | .gt => x > 0 | .ge => x ≥ 0

/-- An atom compares its normalized polynomial with zero. -/
structure Atom (n : Nat) where
  p : Poly n
  cmp : Cmp
  deriving DecidableEq, BEq

/-- Quantifier-free Boolean syntax. Negation is permitted at every node. -/
inductive QF (n : Nat) where
  | atom (a : Atom n)
  | tt | ff
  | not (p : QF n)
  | and (p q : QF n)
  | or (p q : QF n)
  deriving DecidableEq, BEq

namespace QF

/-- Number of nodes in the expanded syntax tree. -/
def nodeCount : QF n → Nat
  | .atom _ | .tt | .ff => 1
  | .not p => 1 + p.nodeCount
  | .and p q | .or p q => 1 + p.nodeCount + q.nodeCount

/-- Transform every polynomial, preserving Boolean structure. -/
def map (f : Poly n → Poly m) : QF n → QF m
  | .atom a => .atom ⟨f a.p, a.cmp⟩
  | .tt => .tt | .ff => .ff
  | .not p => .not (map f p)
  | .and p q => .and (map f p) (map f q)
  | .or p q => .or (map f p) (map f q)

/-- Polynomials in left-to-right atom order, retaining repeated atoms. -/
def polys (p : QF n) : List (Poly n) := go p [] where
  go : QF n → List (Poly n) → List (Poly n)
    | .atom a, tail => a.p :: tail
    | .tt, tail | .ff, tail => tail
    | .not p, tail => go p tail
    | .and p q, tail | .or p q, tail => go p (go q tail)

/-- The accumulator only appends a suffix to the polynomial list. -/
theorem polys_go_append (p : QF n) (tail : List (Poly n)) :
    polys.go p tail = polys.go p [] ++ tail := by
  induction p generalizing tail with
  | atom a => rfl
  | tt | ff => rfl
  | not p ih =>
      change polys.go p tail = polys.go p [] ++ tail
      exact ih tail
  | and p q ihp ihq | or p q ihp ihq =>
      change polys.go p (polys.go q tail) =
        polys.go p (polys.go q []) ++ tail
      calc
        polys.go p (polys.go q tail) =
            polys.go p [] ++ polys.go q tail := ihp _
        _ = polys.go p [] ++ (polys.go q [] ++ tail) := by rw [ihq]
        _ = (polys.go p [] ++ polys.go q []) ++ tail :=
              (List.append_assoc _ _ _).symm
        _ = polys.go p (polys.go q []) ++ tail :=
              (congrArg (fun ys => ys ++ tail) (ihp (polys.go q []))).symm

@[simp] theorem polys_atom (a : Atom n) : (QF.atom a).polys = [a.p] := rfl
@[simp] theorem polys_not (p : QF n) : p.not.polys = p.polys := rfl
@[simp] theorem polys_and (p q : QF n) :
    (p.and q).polys = p.polys ++ q.polys :=
  polys_go_append p (polys.go q [])
@[simp] theorem polys_or (p q : QF n) :
    (p.or q).polys = p.polys ++ q.polys :=
  polys_go_append p (polys.go q [])

/-- Maximum normalized exponent of the selected coordinate. -/
def degree (i : Fin n) : QF n → Nat
  | .atom a => a.p.degreeOf i
  | .tt | .ff => 0
  | .not p => p.degree i
  | .and p q | .or p q => max (p.degree i) (q.degree i)

/-- Mark every coordinate with a positive exponent in some term of the formula. -/
def markSupport (p : QF n) (mask : Array Bool) : Array Bool :=
  p.polys.foldl (fun mask a => a.foldTerms (fun mask m _ =>
    (List.finRange n).foldl (fun mask (i : Fin n) =>
      if m[i] != 0 then mask.set! i.val true else mask)
      mask) mask) mask

/-- Coordinates occurring in some normalized atom, in coordinate order.
One traversal marks the occurring coordinates; the list is read off the marks. -/
def support (p : QF n) : List (Fin n) :=
  let mask := p.markSupport (Array.replicate n false)
  (List.finRange n).filter fun i => mask[i.val]!

/-- Coordinate substitution. Colliding coordinates combine exponents and terms. -/
def rename (σ : Fin n → Fin m) : QF n → QF m :=
  map (MvPoly.rename Mono.lex σ)

/-- Exchange two valid coordinates, fixing every other coordinate. -/
def exchange (i j k : Fin n) : Fin n :=
  if k = i then j else if k = j then i else k

theorem exchange_involutive (i j k : Fin n) : exchange i j (exchange i j k) = k := by
  by_cases hi : k = i
  · subst k; by_cases hij : i = j <;> simp [exchange, hij, eq_comm]
  · by_cases hj : k = j
    · subst k; simp [exchange, hi]
    · simp [exchange, hi, hj]

/-- Move the selected coordinate to the last slot by a checked transposition. -/
def moveLast (i : Fin (n + 1)) : QF (n + 1) → QF (n + 1) :=
  rename (exchange i ⟨n, Nat.lt_succ_self n⟩)

/-- External coordinate selection rejects out-of-range identifiers. -/
def moveLast? (i : Nat) (p : QF (n + 1)) : Option (QF (n + 1)) :=
  if h : i < n + 1 then some (p.moveLast ⟨i, h⟩) else none

/-- Append an unused last coordinate. -/
def lift : QF n → QF (n + 1) := rename Fin.castSucc

/-- Remove a coordinate known absent from every normalized atom. -/
def drop (i : Fin (n + 1)) (p : QF (n + 1)) (_h : p.degree i = 0) : QF n :=
  p.map fun a => MvPoly.ofTerms
    (a.termsList.map fun (m, c) => (MvPoly.removeVar i m, c))

end QF

/-! Order-preserving coordinate maps.
Appending a zero exponent and removing a coordinate that is zero in every
monomial both preserve strict `Mono.lex` order, so `lift` compiles to one
in-order rebuild of each atom's terms and `drop` to a degree scan followed by
one in-order rebuild, with no sorting or combining. -/

namespace Poly

/-- Rebuild a polynomial by a monomial map that preserves strict `Mono.lex`
order on its terms, in one in-order pass. -/
def mapMonos (f : Mono n → Mono k) (p : Poly n)
    (hf : ∀ a ∈ p.termsList, ∀ b ∈ p.termsList, Mono.lex a.1 b.1 = .lt →
      Mono.lex (f a.1) (f b.1) = .lt) : Poly k where
  terms := p.terms.map fun t => (f t.1, t.2)
  sorted := by
    simp only [Array.toList_map, MvPoly.Terms.Sorted, List.pairwise_map]
    exact p.sorted.imp_of_mem fun ha hb h => hf _ ha _ hb h
  nonzero := by
    simp only [Array.toList_map]
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact p.nonzero u hu

theorem termsList_mapMonos (f : Mono n → Mono k) (p : Poly n) (hf) :
    (mapMonos f p hf).termsList = p.termsList.map fun t => (f t.1, t.2) := by
  simp [mapMonos, MvPoly.termsList]

/-- On a strictly increasing list with nonzero coefficients, lookup is the
coefficient sum at the monomial. -/
theorem get?_eq_opt [DecidableEq Int] {l : List (Mono n × Int)}
    (hs : MvPoly.Terms.Sorted Mono.lex l) (hz : ∀ t ∈ l, t.2 ≠ 0) (k : Mono n) :
    MvPoly.Terms.get? Mono.lex k l = MvPoly.Terms.opt (MvPoly.Terms.sumAt k l) := by
  induction l with
  | nil => simp [MvPoly.Terms.get?, MvPoly.Terms.opt, MvPoly.Terms.sumAt]
  | cons t ts ih =>
    obtain ⟨hlt, hts⟩ := MvPoly.Terms.sorted_cons.mp hs
    rw [MvPoly.Terms.get?_cons]
    by_cases hk : k = t.1
    · subst hk
      have hnil : ts.filter (fun u => u.1 = t.1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu he
        have := hlt u hu
        rw [show u.1 = t.1 from of_decide_eq_true he, Std.ReflCmp.compare_self (cmp := (Mono.lex : Mono n → Mono n → Ordering))] at this
        cases this
      have ht : t.2 ≠ 0 := hz t (List.mem_cons_self ..)
      simp [MvPoly.Terms.sumAt, hnil, MvPoly.Terms.opt, ht]
    · simp only [hk, ↓reduceIte]
      rw [ih hts (fun u hu => hz u (List.mem_cons_of_mem _ hu))]
      have : (decide (t.1 = k)) = false := decide_eq_false fun h => hk h.symm
      simp [MvPoly.Terms.sumAt, this]

/-- Building from an already canonical term list returns that list. -/
theorem termsList_ofTerms_sorted {l : List (Mono n × Int)}
    (hs : MvPoly.Terms.Sorted Mono.lex l) (hz : ∀ t ∈ l, t.2 ≠ 0) :
    (MvPoly.ofTerms l : Poly n).termsList = l := by
  rw [MvPoly.termsList_ofTerms, ← MvPoly.Terms.sortCombine_eq_ofList]
  unfold MvPoly.Terms.sortCombine
  apply MvPoly.Terms.ext
    (MvPoly.Terms.sorted_combine (MvPoly.Terms.weaklySorted_mergeSort l)) hs
  intro k
  rw [MvPoly.Terms.get?_combine (MvPoly.Terms.weaklySorted_mergeSort l),
    get?_eq_opt hs hz, MvPoly.Terms.sumAt, MvPoly.Terms.sumAt,
    MvPoly.Terms.filter_mergeSort]

/-- A common zero last exponent leaves the lexicographic comparison unchanged. -/
theorem lex_append_zero (a b : Mono n) :
    Mono.lex (a ++ #v[0]) (b ++ #v[0]) = Mono.lex a b := by
  unfold Mono.lex
  rw [Vector.toList_append, Vector.toList_append,
    List.compareLex_append_append_of_length_eq (by simp)]
  cases List.compareLex compare a.toList b.toList <;> rfl

/-- Renaming along `Fin.castSucc` appends a zero exponent. -/
theorem rename_castSucc (a : Mono n) : Mono.rename Fin.castSucc a = a ++ #v[0] := by
  have key : ∀ (l : List (Fin n)) (acc j : Nat) (hj : j < n + 1), l.Nodup →
      l.foldl (fun acc i => acc + if i.castSucc = ⟨j, hj⟩ then a[i] else 0) acc =
        acc + if h : j < n then (if (⟨j, h⟩ : Fin n) ∈ l then a[j] else 0) else 0 := by
    intro l
    induction l with
    | nil => intro acc j hj _; simp
    | cons i is ih =>
      intro acc j hj hnd
      obtain ⟨hi, hnd⟩ := List.nodup_cons.mp hnd
      rw [List.foldl_cons, ih _ j hj hnd]
      by_cases hij : i.val = j
      · subst hij
        have hc : i.castSucc = ⟨i.val, hj⟩ := Fin.ext rfl
        simp [hc, hi]
      · have hc : i.castSucc ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
        simp only [hc, ↓reduceIte]
        by_cases h : j < n
        · have hm : ((⟨j, h⟩ : Fin n) ∈ i :: is) ↔ (⟨j, h⟩ : Fin n) ∈ is := by
            simp only [List.mem_cons]
            exact ⟨fun h' => h'.resolve_left fun e => hij (congrArg Fin.val e).symm, Or.inr⟩
          simp [h, hm]
        · simp [h]
  apply Vector.ext
  intro j hj
  simp only [Mono.rename, Hex.Vector.getElem_ofFn']
  rw [key _ 0 j hj (List.nodup_finRange n)]
  by_cases h : j < n
  · simp [h]
  · have : j = n := by omega
    subst this
    simp

/-- The exponent list after inserting a coordinate. -/
theorem toList_insertVar (i : Fin (n + 1)) (e : Nat) (m : Mono n) :
    (MvPoly.insertVar i e m).toList = m.toList.take i.val ++ e :: m.toList.drop i.val := by
  have hi := i.isLt
  apply List.ext_getElem
  · simp; omega
  intro j h₁ h₂
  simp only [Vector.getElem_toList, MvPoly.insertVar, Hex.Vector.getElem_ofFn']
  by_cases hji : j = i.val
  · subst hji
    rw [List.getElem_append_right (by simp; omega)]
    have h0 : i.val - min i.val n = 0 := by omega
    simp [h0]
  · by_cases hlt : j < i.val
    · rw [List.getElem_append_left (by simp; omega)]
      simp [hji, hlt]
    · rw [List.getElem_append_right (by simp; omega)]
      have hlen : (m.toList.take i.val).length = i.val := by simp; omega
      have hpos : j - (m.toList.take i.val).length ≠ 0 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      simp only [hk, List.getElem_cons_succ, List.getElem_drop, Vector.getElem_toList]
      simp [hji, hlt]
      congr 1
      omega

/-- Inserting the same exponent at the same coordinate leaves the
lexicographic comparison unchanged. -/
theorem lex_insertVar (i : Fin (n + 1)) (e : Nat) (a b : Mono n) :
    Mono.lex (MvPoly.insertVar i e a) (MvPoly.insertVar i e b) = Mono.lex a b := by
  unfold Mono.lex
  rw [toList_insertVar, toList_insertVar,
    List.compareLex_append_append_of_length_eq (by simp),
    List.compareLex_cons_cons, Std.ReflCmp.compare_self (cmp := (compare : Nat → Nat → Ordering))]
  conv => rhs; rw [← List.take_append_drop i.val a.toList, ← List.take_append_drop i.val b.toList]
  rw [List.compareLex_append_append_of_length_eq (by simp)]
  rfl

/-- Removing a coordinate that is zero in both monomials leaves the
lexicographic comparison unchanged. -/
theorem lex_removeVar (i : Fin (n + 1)) {a b : Mono (n + 1)}
    (ha : Mono.degreeOf i a = 0) (hb : Mono.degreeOf i b = 0) :
    Mono.lex (MvPoly.removeVar i a) (MvPoly.removeVar i b) = Mono.lex a b := by
  conv => rhs; rw [← MvPoly.insertVar_removeVar i a, ← MvPoly.insertVar_removeVar i b, ha, hb]
  exact (lex_insertVar i 0 _ _).symm

/-- `QF.lift` on one atom: append a zero exponent to each term, in order. -/
def lift (p : Poly n) : Poly (n + 1) :=
  mapMonos (fun m => m ++ #v[0]) p fun a _ b _ h => by rw [lex_append_zero]; exact h

theorem lift_eq_rename (p : Poly n) : lift p = MvPoly.rename Mono.lex Fin.castSucc p := by
  rw [MvPoly.rename_eq_impl]
  apply MvPoly.termsList_inj
  unfold MvPoly.renameImpl
  simp only [rename_castSucc]
  rw [termsList_ofTerms_sorted, lift, termsList_mapMonos]
  · simp only [MvPoly.Terms.Sorted, List.pairwise_map]
    exact p.sorted.imp fun h => by rw [lex_append_zero]; exact h
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact p.nonzero u hu

/-- `QF.drop` on one atom: one degree scan, then removal of a coordinate that is
zero in every term by one in-order rebuild. A polynomial containing the
coordinate, which `QF.drop` excludes, falls back to sorting and combining. -/
def drop (i : Fin (n + 1)) (p : Poly (n + 1)) : Poly n :=
  if h : p.degreeOf i = 0 then
    mapMonos (MvPoly.removeVar i) p fun a ha b hb hab => by
      have hz : ∀ t ∈ p.termsList, Mono.degreeOf i t.1 = 0 := fun t ht =>
        Nat.eq_zero_of_le_zero (h ▸ MvPoly.degreeOf_monomial_le i p
          (List.mem_map.mpr ⟨t, ht, rfl⟩))
      rw [lex_removeVar i (hz a ha) (hz b hb)]; exact hab
  else MvPoly.ofTerms (p.termsList.map fun (m, c) => (MvPoly.removeVar i m, c))

theorem drop_eq (i : Fin (n + 1)) (p : Poly (n + 1)) :
    drop i p = MvPoly.ofTerms (p.termsList.map fun (m, c) => (MvPoly.removeVar i m, c)) := by
  unfold drop
  split
  · rename_i h
    apply MvPoly.termsList_inj
    have hz : ∀ t ∈ p.termsList, Mono.degreeOf i t.1 = 0 := fun t ht =>
      Nat.eq_zero_of_le_zero (h ▸ MvPoly.degreeOf_monomial_le i p
        (List.mem_map.mpr ⟨t, ht, rfl⟩))
    rw [termsList_ofTerms_sorted, termsList_mapMonos]
    · simp only [MvPoly.Terms.Sorted, List.pairwise_map]
      exact p.sorted.imp_of_mem fun ha hb hab => by
        rw [lex_removeVar i (hz _ ha) (hz _ hb)]; exact hab
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact p.nonzero u hu
  · rfl

end Poly

namespace QF

/-- Compiled `lift`: each atom is rebuilt in one in-order pass. -/
def liftFast (p : QF n) : QF (n + 1) := p.map Poly.lift

/-- Compiled `drop`: each atom is scanned for the coordinate's degree and
rebuilt in one in-order pass. -/
def dropFast (i : Fin (n + 1)) (p : QF (n + 1)) (_h : p.degree i = 0) : QF n :=
  p.map (Poly.drop i)

@[csimp] theorem lift_eq_fast : @lift = @liftFast := by
  funext n p
  unfold lift liftFast rename
  congr 1
  funext a
  exact (Poly.lift_eq_rename a).symm

@[csimp] theorem drop_eq_fast : @drop = @dropFast := by
  funext n i p h
  unfold drop dropFast
  congr 1
  funext a
  exact (Poly.drop_eq i a).symm

/-- Checked coordinate removal. -/
def drop? (i : Fin (n + 1)) (p : QF (n + 1)) : Option (QF n) :=
  if h : p.degree i = 0 then some (p.drop i h) else none

/-- Push a polarity through Boolean syntax, complementing atom comparisons. -/
def nnfWith (neg : Bool) : QF n → QF n
  | .atom a => .atom ⟨a.p, if neg then a.cmp.complement else a.cmp⟩
  | .tt => if neg then .ff else .tt
  | .ff => if neg then .tt else .ff
  | .not p => nnfWith (!neg) p
  | .and p q => if neg then .or (nnfWith neg p) (nnfWith neg q)
      else .and (nnfWith neg p) (nnfWith neg q)
  | .or p q => if neg then .and (nnfWith neg p) (nnfWith neg q)
      else .or (nnfWith neg p) (nnfWith neg q)

/-- Negation normal form, with no negation nodes. -/
def nnf (p : QF n) : QF n := nnfWith false p

/-- Expand implication before polarity normalization. -/
def imp (p q : QF n) : QF n := .or (.not p) q

/-- Expand biconditional into Boolean connectives. -/
def iff (p q : QF n) : QF n := .and (p.imp q) (q.imp p)

/-- Exact rational evaluation, without quantifying over rationals. -/
def evalRat (p : QF n) (ρ : Fin n → Rat) : Bool :=
  match p with
  | .atom a => a.cmp.evalRat (MvPoly.eval₂ (fun (z : Int) => (z : Rat)) ρ a.p)
  | .tt => true | .ff => false
  | .not p => !p.evalRat ρ
  | .and p q => p.evalRat ρ && q.evalRat ρ
  | .or p q => p.evalRat ρ || q.evalRat ρ

end QF

/-- Real quantifier kinds. -/
inductive Quantifier where
  | existsReal | forallReal
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- A prefix extends the free valuation one last coordinate at a time. -/
inductive Prenex : Nat → Type where
  | matrix (p : QF n) : Prenex n
  | quant (q : Quantifier) (p : Prenex (n + 1)) : Prenex n
  deriving DecidableEq, BEq

/-- A formula with no free parameters. -/
abbrev Sentence := Prenex 0

/-- Number of quantifier and matrix nodes. -/
def Prenex.nodeCount : Prenex n → Nat
  | .matrix p => p.nodeCount
  | .quant _ p => 1 + p.nodeCount

/-- Extend a source-to-target map, fixing the newly appended binder. -/
def extend (σ : Fin n → Fin m) (i : Fin (n + 1)) : Fin (m + 1) :=
  if h : i.val < n then (σ ⟨i.val, h⟩).castSucc else ⟨m, Nat.lt_succ_self m⟩

/-- Rename free coordinates without changing the order or identity of binders. -/
def Prenex.rename (σ : Fin n → Fin m) : Prenex n → Prenex m
  | .matrix p => .matrix (p.rename σ)
  | .quant q p => .quant q (p.rename (extend σ))

/-- A finite coordinate map with constant-time lookup and checked range. -/
structure IndexMap (n m : Nat) where
  indices : Array Nat
  size : indices.size = n
  bounds : ∀ i (h : i < indices.size), indices[i] < m

def IndexMap.get (σ : IndexMap n m) (i : Fin n) : Fin m :=
  ⟨σ.indices[i.val]'(by rw [σ.size]; exact i.isLt),
    σ.bounds i.val (by rw [σ.size]; exact i.isLt)⟩

def IndexMap.push (σ : IndexMap n m) : IndexMap (n + 1) (m + 1) :=
  { indices := σ.indices.push m
    size := by simp [σ.size]
    bounds := by
      intro i hi
      by_cases h : i < σ.indices.size
      · simpa [Array.getElem_push_lt h] using Nat.lt_succ_of_lt (σ.bounds i h)
      · have he : i = σ.indices.size := by simp only [Array.size_push] at hi; omega
        subst i
        simp }

theorem IndexMap.get_push (σ : IndexMap n m) : σ.push.get = extend σ.get := by
  funext i
  have hs := σ.size
  apply Fin.ext
  simp only [IndexMap.get, IndexMap.push, extend]
  split
  next h => simp [Array.getElem_push_lt (show i.val < σ.indices.size by omega)]
  next h =>
    have hi : i.val = σ.indices.size := by omega
    simp [hi]

def IndexMap.ofFn (σ : Fin n → Fin m) : IndexMap n m :=
  { indices := Array.ofFn fun i => (σ i).val
    size := by simp
    bounds := by intro i hi; simp only [Array.getElem_ofFn]; exact (σ ⟨i, by simpa using hi⟩).isLt }

theorem IndexMap.get_ofFn (σ : Fin n → Fin m) : (IndexMap.ofFn σ).get = σ := by
  funext i
  apply Fin.ext
  simp [IndexMap.ofFn, IndexMap.get]

/-- A free-coordinate map shifted past `d` appended binders, which keep their
offset from the free arity. -/
def shift (σ : Fin n → Fin m) (d : Nat) (i : Fin (n + d)) : Fin (m + d) :=
  if h : i.val < n then (σ ⟨i.val, h⟩).castAdd d else ⟨i.val - n + m, by omega⟩

theorem shift_zero (σ : Fin n → Fin m) : shift σ 0 = σ := by
  funext i
  simp [shift]

theorem shift_succ (σ : Fin n → Fin m) (d : Nat) :
    shift σ (d + 1) = extend (shift σ d) := by
  funext i
  apply Fin.ext
  have hi := i.isLt
  by_cases h : i.val < n
  · have h' : i.val < n + d := by omega
    simp [shift, extend, h, h']
  · by_cases h' : i.val < n + d
    · simp [shift, extend, h, h']
    · have he : i.val = n + d := by omega
      have h'' : ¬ n + d < n := by omega
      simp [shift, extend, he, h'']
      omega

/-- Compile prefix renaming: walk the prefix counting binders, then build one
lookup table for the matrix on its first coordinate lookup. A matrix without
monomials builds no table and calls `σ` not at all. -/
def Prenex.renameFast (σ : Fin n → Fin m) (p : Prenex n) : Prenex m :=
  go σ 0 p
where
  go {n m : Nat} (σ : Fin n → Fin m) (d : Nat) : Prenex (n + d) → Prenex (m + d)
    | .matrix p =>
      let t : Thunk (IndexMap (n + d) (m + d)) := Thunk.mk fun _ => IndexMap.ofFn (shift σ d)
      .matrix (p.rename fun i => t.get.get i)
    | .quant q p => .quant q (go σ (d + 1) p)

theorem Prenex.renameFast.go_correct (σ : Fin n → Fin m) (d : Nat) (p : Prenex (n + d)) :
    renameFast.go σ d p = p.rename (shift σ d) := by
  induction d, p using renameFast.go.induct σ with
  | case1 d p =>
    have hf : (fun i => (Thunk.mk fun _ => IndexMap.ofFn (shift σ d)).get.get i) = shift σ d :=
      funext fun i => congrFun (IndexMap.get_ofFn (shift σ d)) i
    simp only [renameFast.go, rename]
    exact congrArg (fun f => Prenex.matrix (QF.rename f p)) hf
  | case2 d q p ih => simp only [renameFast.go, rename, ih, shift_succ]

@[csimp] theorem Prenex.rename_eq_fast : @Prenex.rename = @Prenex.renameFast := by
  funext n m σ p
  rw [renameFast, renameFast.go_correct, shift_zero]

end Hex.RealFormula
