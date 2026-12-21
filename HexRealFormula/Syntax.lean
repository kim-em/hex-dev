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
  /-- `p = 0`. -/
  | eq
  /-- `p ≠ 0`. -/
  | ne
  /-- `p < 0`. -/
  | lt
  /-- `p ≤ 0`. -/
  | le
  /-- `p > 0`. -/
  | gt
  /-- `p ≥ 0`. -/
  | ge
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
  /-- The polynomial compared with zero. -/
  p : Poly n
  /-- The comparison with zero. -/
  cmp : Cmp
  deriving DecidableEq, BEq

/-- Quantifier-free Boolean syntax. Negation is permitted at every node. -/
inductive QF (n : Nat) where
  /-- A comparison atom. -/
  | atom (a : Atom n)
  /-- Truth. -/
  | tt
  /-- Falsity. -/
  | ff
  /-- Negation. -/
  | not (p : QF n)
  /-- Conjunction. -/
  | and (p q : QF n)
  /-- Disjunction. -/
  | or (p q : QF n)
  /-- Biconditional. -/
  | iff (p q : QF n)
  deriving DecidableEq, BEq

namespace QF

/-- Number of nodes in the expanded syntax tree. -/
def nodeCount : QF n → Nat
  | .atom _ | .tt | .ff => 1
  | .not p => 1 + p.nodeCount
  | .and p q | .or p q | .iff p q => 1 + p.nodeCount + q.nodeCount

/-- Transform every polynomial, preserving Boolean structure. -/
def map (f : Poly n → Poly m) : QF n → QF m
  | .atom a => .atom ⟨f a.p, a.cmp⟩
  | .tt => .tt | .ff => .ff
  | .not p => .not (map f p)
  | .and p q => .and (map f p) (map f q)
  | .or p q => .or (map f p) (map f q)
  | .iff p q => .iff (map f p) (map f q)

/-- Polynomials in left-to-right atom order, retaining repeated atoms. -/
def polys (p : QF n) : List (Poly n) := go p [] where
  /-- Prepend the polynomials of a formula, in atom order, to `tail`. -/
  go : QF n → List (Poly n) → List (Poly n)
    | .atom a, tail => a.p :: tail
    | .tt, tail | .ff, tail => tail
    | .not p, tail => go p tail
    | .and p q, tail | .or p q, tail | .iff p q, tail => go p (go q tail)

/-- The accumulator only appends a suffix to the polynomial list. -/
theorem polys_go_append (p : QF n) (tail : List (Poly n)) :
    polys.go p tail = polys.go p [] ++ tail := by
  induction p generalizing tail with
  | atom a => rfl
  | tt | ff => rfl
  | not p ih =>
      change polys.go p tail = polys.go p [] ++ tail
      exact ih tail
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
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

/-- An atom contributes its one polynomial. -/
@[simp] theorem polys_atom (a : Atom n) : (QF.atom a).polys = [a.p] := rfl
/-- Truth has no polynomials. -/
@[simp] theorem polys_tt : (QF.tt : QF n).polys = [] := rfl
/-- Falsity has no polynomials. -/
@[simp] theorem polys_ff : (QF.ff : QF n).polys = [] := rfl
/-- Negation leaves the polynomials unchanged. -/
@[simp] theorem polys_not (p : QF n) : p.not.polys = p.polys := rfl
/-- A conjunction lists the left operand's polynomials, then the right's. -/
@[simp] theorem polys_and (p q : QF n) :
    (p.and q).polys = p.polys ++ q.polys :=
  polys_go_append p (polys.go q [])
/-- A disjunction lists the left operand's polynomials, then the right's. -/
@[simp] theorem polys_or (p q : QF n) :
    (p.or q).polys = p.polys ++ q.polys :=
  polys_go_append p (polys.go q [])
/-- A biconditional lists the left operand's polynomials, then the right's. -/
@[simp] theorem polys_iff (p q : QF n) :
    (p.iff q).polys = p.polys ++ q.polys :=
  polys_go_append p (polys.go q [])

/-- Maximum normalized exponent of the selected coordinate. -/
def degree (i : Fin n) : QF n → Nat
  | .atom a => a.p.degreeOf i
  | .tt | .ff => 0
  | .not p => p.degree i
  | .and p q | .or p q | .iff p q => max (p.degree i) (q.degree i)

/-- Coordinates occurring in some normalized atom, in coordinate order.
One traversal marks the occurring coordinates in a mask of size `n`, walking
one coordinate range shared by every term; the list is read off the marks. -/
def support (p : QF n) : List (Fin n) :=
  let coords := List.finRange n
  let mask := p.polys.foldl (fun mask a => a.foldTerms (fun mask m _ =>
    coords.foldl (fun mask (i : Fin n) =>
      if m[i] != 0 then mask.set! i.val true else mask)
      mask) mask) (Array.replicate n false)
  coords.filter fun i => mask[i.val]!

/-- Coordinate substitution. Colliding coordinates combine exponents and terms. -/
def rename (σ : Fin n → Fin m) : QF n → QF m :=
  map (MvPoly.rename Mono.lex σ)

/-- Exchange two valid coordinates, fixing every other coordinate. -/
def exchange (i j k : Fin n) : Fin n :=
  if k = i then j else if k = j then i else k

/-- Exchanging the same two coordinates twice is the identity: `exchange i j` is an
involution, and in particular a bijection of the coordinates. -/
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
in-order rebuild of each atom's terms and `drop`, given the coordinate's
absence, to one in-order rebuild, with no sorting or combining. -/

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

/-- The terms of `mapMonos f p` are those of `p` with `f` applied to each monomial, in
the same order. -/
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

/-- The in-order `Poly.lift` agrees with renaming along `Fin.castSucc`. -/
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

/-- `QF.drop` on one atom whose removed coordinate is known absent: one
in-order rebuild, with no degree scan, sorting or combining. -/
def dropOf (i : Fin (n + 1)) (p : Poly (n + 1)) (h : p.degreeOf i = 0) : Poly n :=
  mapMonos (MvPoly.removeVar i) p fun a ha b hb hab => by
    have hz : ∀ t ∈ p.termsList, Mono.degreeOf i t.1 = 0 := fun t ht =>
      Nat.eq_zero_of_le_zero (h ▸ MvPoly.degreeOf_monomial_le i p
        (List.mem_map.mpr ⟨t, ht, rfl⟩))
    rw [lex_removeVar i (hz a ha) (hz b hb)]; exact hab

/-- The in-order `Poly.dropOf` agrees with removing the coordinate and renormalizing. -/
theorem dropOf_eq (i : Fin (n + 1)) (p : Poly (n + 1)) (h : p.degreeOf i = 0) :
    dropOf i p h =
      MvPoly.ofTerms (p.termsList.map fun (m, c) => (MvPoly.removeVar i m, c)) := by
  apply MvPoly.termsList_inj
  have hz : ∀ t ∈ p.termsList, Mono.degreeOf i t.1 = 0 := fun t ht =>
    Nat.eq_zero_of_le_zero (h ▸ MvPoly.degreeOf_monomial_le i p
      (List.mem_map.mpr ⟨t, ht, rfl⟩))
  rw [termsList_ofTerms_sorted, dropOf, termsList_mapMonos]
  · simp only [MvPoly.Terms.Sorted, List.pairwise_map]
    exact p.sorted.imp_of_mem fun ha hb hab => by
      rw [lex_removeVar i (hz _ ha) (hz _ hb)]; exact hab
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact p.nonzero u hu


/-- In strict lexicographic order the first exponent never decreases. -/
private theorem headD_le_of_compareLex :
    ∀ (a b : List Nat), (List.compareLex compare a b).isLE → a.headD 0 ≤ b.headD 0
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], h => by simp [List.compareLex] at h
  | x :: _, y :: _, h => by
    rw [List.compareLex_cons_cons] at h
    simp only [List.headD_cons]
    cases hc : compare x y
    · exact Nat.le_of_lt (Nat.compare_eq_lt.mp hc)
    · exact Nat.le_of_eq (Nat.compare_eq_eq.mp hc)
    · simp [hc, Ordering.then] at h

/-- Coordinate `0` of a monomial is the head of its exponent list. -/
private theorem getElem_eq_headD (m : Mono n) (i : Fin n) (hi : i.1 = 0) :
    m[i] = m.toList.headD 0 := by
  obtain ⟨i, hlt⟩ := i
  simp only at hi
  subst hi
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, Vector.getElem?_toList,
    Vector.getElem?_eq_getElem hlt]
  rfl

/-- `degreeOf i p`, reading coordinate `0` off the greatest term: in the
lexicographic order the first exponent never decreases along the terms. -/
def degreeAt (i : Fin n) (p : Poly n) : Nat :=
  if i.1 = 0 then (p.maxTerm?.map fun t => t.1[i]).getD 0 else p.degreeOf i

/-- `degreeAt` equals `degreeOf`: at coordinate `0` it reads the greatest term, and
elsewhere it is `degreeOf` itself. -/
theorem degreeAt_eq (i : Fin n) (p : Poly n) : p.degreeAt i = p.degreeOf i := by
  unfold degreeAt
  split
  · rename_i hi
    have hfold (l : List (Mono n × Int)) (init B : Nat) (h0 : init ≤ B)
        (hl : ∀ t ∈ l, t.1[i] ≤ B) :
        l.foldl (fun d t => max d (Mono.degreeOf i t.1)) init ≤ B := by
      induction l generalizing init with
      | nil => exact h0
      | cons t l ih =>
        exact ih _ (Nat.max_le.2 ⟨h0, hl t List.mem_cons_self⟩)
          fun u hu => hl u (List.mem_cons_of_mem _ hu)
    cases hm : p.maxTerm? with
    | none =>
      have hnil : p.termsList = [] := by
        unfold MvPoly.maxTerm? at hm
        unfold MvPoly.termsList
        simpa [Array.back?_eq_none_iff] using hm
      show 0 = p.degreeOf i
      rw [MvPoly.degreeOf_eq, MvPoly.foldTerms_eq_foldl_termsList, hnil]
      rfl
    | some t =>
      obtain ⟨m, c⟩ := t
      obtain ⟨hc, hbound⟩ := (MvPoly.maxTerm?_eq_some_iff p m c).1 hm
      have hmem : m ∈ p.monomials :=
        (MvPoly.mem_monomials_iff_isSome m p).2 (by simp [hc])
      show m[i] = p.degreeOf i
      apply Nat.le_antisymm
      · exact MvPoly.degreeOf_monomial_le i p hmem
      · rw [MvPoly.degreeOf_eq, MvPoly.foldTerms_eq_foldl_termsList]
        apply hfold _ _ _ (Nat.zero_le _)
        intro u hu
        have hk : u.1 ∈ p.monomials := List.mem_map.2 ⟨u, hu, rfl⟩
        rw [getElem_eq_headD u.1 i hi, getElem_eq_headD m i hi]
        exact headD_le_of_compareLex _ _ (hbound u.1 hk)
  · rfl

end Poly

namespace QF

/-- Compiled `degree`: at coordinate `0` each atom reads its greatest term
(`Poly.degreeAt`) instead of scanning every term. -/
def degreeFast (i : Fin n) : QF n → Nat
  | .atom a => a.p.degreeAt i
  | .tt | .ff => 0
  | .not p => p.degreeFast i
  | .and p q | .or p q | .iff p q => max (p.degreeFast i) (q.degreeFast i)

/-- `degree` compiles to `degreeFast`. -/
@[csimp] theorem degree_eq_fast : @degree = @degreeFast := by
  funext n i p
  induction p with
  | atom a => exact (Poly.degreeAt_eq i a.p).symm
  | tt | ff => rfl
  | not p ih => simp only [degree, degreeFast, ih]
  | and p q ihp ihq => simp only [degree, degreeFast, ihp, ihq]
  | or p q ihp ihq => simp only [degree, degreeFast, ihp, ihq]
  | iff p q ihp ihq => simp only [degree, degreeFast, ihp, ihq]

/-- Compiled `lift`: each atom is rebuilt in one in-order pass. -/
def liftFast (p : QF n) : QF (n + 1) := p.map Poly.lift

/-- Compiled `drop`: the absence proof is split down the formula, so each atom
is rebuilt in one in-order pass without rescanning its degree. -/
def dropFast (i : Fin (n + 1)) : (p : QF (n + 1)) → p.degree i = 0 → QF n
  | .atom a, h => .atom ⟨Poly.dropOf i a.p h, a.cmp⟩
  | .tt, _ => .tt
  | .ff, _ => .ff
  | .not p, h => .not (dropFast i p h)
  | .and p q, h => .and (dropFast i p (Nat.max_eq_zero_iff.mp h).1)
      (dropFast i q (Nat.max_eq_zero_iff.mp h).2)
  | .or p q, h => .or (dropFast i p (Nat.max_eq_zero_iff.mp h).1)
      (dropFast i q (Nat.max_eq_zero_iff.mp h).2)
  | .iff p q, h => .iff (dropFast i p (Nat.max_eq_zero_iff.mp h).1)
      (dropFast i q (Nat.max_eq_zero_iff.mp h).2)

/-- `dropFast` agrees with `drop` on every formula and absence proof. -/
theorem dropFast_eq (i : Fin (n + 1)) (p : QF (n + 1)) (h : p.degree i = 0) :
    dropFast i p h = p.drop i h := by
  induction p with
  | atom a => exact congrArg (fun q => QF.atom ⟨q, a.cmp⟩) (Poly.dropOf_eq i a.p h)
  | tt | ff => rfl
  | not p ih => exact congrArg QF.not (ih h)
  | and p q ihp ihq =>
    have h' := Nat.max_eq_zero_iff.mp h
    change QF.and (dropFast i p h'.1) (dropFast i q h'.2) = QF.and (p.drop i h'.1) (q.drop i h'.2)
    rw [ihp, ihq]
  | or p q ihp ihq =>
    have h' := Nat.max_eq_zero_iff.mp h
    change QF.or (dropFast i p h'.1) (dropFast i q h'.2) = QF.or (p.drop i h'.1) (q.drop i h'.2)
    rw [ihp, ihq]
  | iff p q ihp ihq =>
    have h' := Nat.max_eq_zero_iff.mp h
    change QF.iff (dropFast i p h'.1) (dropFast i q h'.2) = QF.iff (p.drop i h'.1) (q.drop i h'.2)
    rw [ihp, ihq]

/-- `lift` compiles to `liftFast`. -/
@[csimp] theorem lift_eq_fast : @lift = @liftFast := by
  funext n p
  unfold lift liftFast rename
  congr 1
  funext a
  exact (Poly.lift_eq_rename a).symm

/-- `drop` compiles to `dropFast`. -/
@[csimp] theorem drop_eq_fast : @drop = @dropFast := by
  funext n i p h
  exact (dropFast_eq i p h).symm

/-- Checked coordinate removal. -/
def drop? (i : Fin (n + 1)) (p : QF (n + 1)) : Option (QF n) :=
  if h : p.degree i = 0 then some (p.drop i h) else none

/-- Whether coordinate `i` has exponent zero in every term of every atom. The
check stops at the first occurrence; at coordinate `0` each atom reads its
greatest term (`Poly.degreeAt`). -/
def absent (i : Fin n) : QF n → Bool
  | .atom a => if i.1 = 0 then a.p.degreeAt i == 0 else a.p.terms.all fun t => t.1[i] == 0
  | .tt | .ff => true
  | .not p => p.absent i
  | .and p q | .or p q | .iff p q => p.absent i && q.absent i

/-- A running maximum is zero exactly when the start and every value are zero. -/
private theorem foldl_max_eq_zero {α : Type} (f : α → Nat) (l : List α) (d : Nat) :
    l.foldl (fun d x => max d (f x)) d = 0 ↔ d = 0 ∧ ∀ x ∈ l, f x = 0 := by
  induction l generalizing d with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Nat.max_eq_zero_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Absence is zero degree. -/
theorem absent_iff (i : Fin n) (p : QF n) : p.absent i = true ↔ p.degree i = 0 := by
  induction p with
  | atom a =>
    simp only [absent, degree]
    split
    · simp [Poly.degreeAt_eq]
    simp only [MvPoly.degreeOf, MvPoly.foldTerms_eq_foldl_termsList,
      MvPoly.termsList, ← Array.all_toList, List.all_eq_true, beq_iff_eq, Mono.degreeOf]
    rw [foldl_max_eq_zero (fun t : Mono n × Int => t.1[i])]
    simp
  | tt | ff => simp [absent, degree]
  | not p ih => exact ih
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    simp only [absent, degree, Bool.and_eq_true, ihp, ihq, Nat.max_eq_zero_iff]

/-- Marking one monomial over `coords` keeps the mask size and sets exactly the
listed coordinates at which the monomial is nonzero. -/
private theorem mark_spec (m : Mono n) :
    ∀ (coords : List (Fin n)) (mask : Array Bool), mask.size = n →
      (coords.foldl (fun mask (i : Fin n) =>
          if m[i] != 0 then mask.set! i.val true else mask) mask).size = n ∧
      ∀ j : Fin n, (coords.foldl (fun mask (i : Fin n) =>
          if m[i] != 0 then mask.set! i.val true else mask) mask)[j.val]? =
        mask[j.val]?.map (· || decide (j ∈ coords ∧ m[j] ≠ 0))
  | [], mask, hs => by simp [hs]
  | i :: is, mask, hs => by
    have hs' : (if m[i] != 0 then mask.set! i.val true else mask).size = n := by
      split <;> simp [hs]
    obtain ⟨h1, h2⟩ := mark_spec m is _ hs'
    refine ⟨by simpa only [List.foldl_cons] using h1, fun j => ?_⟩
    rw [List.foldl_cons, h2 j]
    have hj : j.val < mask.size := hs ▸ j.isLt
    have hstep : (if m[i] != 0 then mask.set! i.val true else mask)[j.val]? =
        mask[j.val]?.map (· || decide (j = i ∧ m[i] ≠ 0)) := by
      by_cases hm : m[i.val] = 0
      · simp [hm]
      · by_cases hji : j = i
        · subst hji
          simp [hm, Array.set!, hj]
        · have hv : i.val ≠ j.val := fun h => hji (Fin.ext h).symm
          simp [hm, Array.set!, Array.getElem?_setIfInBounds_ne hv, hji]
    rw [hstep, Option.map_map]
    congr 1
    funext b
    by_cases hji : j = i
    · subst hji; cases b <;> simp
    · cases b <;> simp [hji]

/-- Marking every term of a term list: the mask size is kept, and a coordinate is
set exactly when it was set or some term is nonzero there. -/
private theorem markTerms_spec (coords : List (Fin n)) (hc : ∀ j, j ∈ coords) :
    ∀ (ts : List (Mono n × Int)) (mask : Array Bool), mask.size = n →
      (ts.foldl (fun mask t => coords.foldl (fun mask (i : Fin n) =>
          if t.1[i] != 0 then mask.set! i.val true else mask) mask) mask).size = n ∧
      ∀ j : Fin n, (ts.foldl (fun mask t => coords.foldl (fun mask (i : Fin n) =>
          if t.1[i] != 0 then mask.set! i.val true else mask) mask) mask)[j.val]? =
        mask[j.val]?.map (· || decide (∃ t ∈ ts, t.1[j] ≠ 0))
  | [], mask, hs => by simp [hs]
  | t :: ts, mask, hs => by
    obtain ⟨h1, h2⟩ := mark_spec t.1 coords mask hs
    obtain ⟨h3, h4⟩ := markTerms_spec coords hc ts _ h1
    refine ⟨by simpa only [List.foldl_cons] using h3, fun j => ?_⟩
    rw [List.foldl_cons, h4 j, h2 j, Option.map_map]
    congr 1
    funext b
    have := hc j
    by_cases ht : t.1[j.val] = 0 <;> cases b <;> simp [ht, this]

/-- A coordinate is in the support exactly when its degree is nonzero. -/
theorem mem_support (i : Fin n) (p : QF n) : i ∈ p.support ↔ p.degree i ≠ 0 := by
  have hc : ∀ j, j ∈ List.finRange n := List.mem_finRange
  have hpolys : ∀ (l : List (Poly n)) (mask : Array Bool), mask.size = n →
      (l.foldl (fun mask a => a.foldTerms (fun mask m _ =>
          (List.finRange n).foldl (fun mask (i : Fin n) =>
            if m[i] != 0 then mask.set! i.val true else mask) mask) mask) mask).size = n ∧
      ∀ j : Fin n, (l.foldl (fun mask a => a.foldTerms (fun mask m _ =>
          (List.finRange n).foldl (fun mask (i : Fin n) =>
            if m[i] != 0 then mask.set! i.val true else mask) mask) mask) mask)[j.val]? =
        mask[j.val]?.map (· || decide (∃ a ∈ l, ∃ t ∈ a.termsList, t.1[j] ≠ 0)) := by
    intro l
    induction l with
    | nil => intro mask hs; simp [hs]
    | cons a l ih =>
      intro mask hs
      simp only [List.foldl_cons, MvPoly.foldTerms_eq_foldl_termsList] at ih ⊢
      obtain ⟨h1, h2⟩ := markTerms_spec (List.finRange n) hc a.termsList mask hs
      obtain ⟨h3, h4⟩ := ih _ h1
      refine ⟨h3, fun j => ?_⟩
      rw [h4 j, h2 j, Option.map_map]
      congr 1
      funext b
      cases b <;> simp [List.mem_cons, or_and_right, exists_or, ← Bool.decide_or]
  have hdeg : ∀ q : QF n, q.degree i = 0 ↔ ∀ a ∈ q.polys, ∀ t ∈ a.termsList, t.1[i] = 0 := by
    intro q
    induction q with
    | atom a =>
      simp only [degree, polys_atom, List.mem_singleton, forall_eq,
        MvPoly.degreeOf, MvPoly.foldTerms_eq_foldl_termsList, Mono.degreeOf]
      rw [foldl_max_eq_zero (fun t : Mono n × Int => t.1[i])]
      simp
    | tt | ff => simp [degree]
    | not q ih => simpa [degree] using ih
    | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
      simp only [degree, Nat.max_eq_zero_iff, ihp, ihq, polys_and, polys_or, polys_iff,
        List.mem_append]
      exact ⟨fun ⟨h1, h2⟩ a ha => ha.elim (h1 a) (h2 a),
        fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩⟩
  obtain ⟨-, hmask⟩ := hpolys p.polys (Array.replicate n false) (by simp)
  have hm := hmask i
  simp only [support, List.mem_filter, hc i, true_and, getElem!_def, hm,
    Array.getElem?_replicate, i.isLt, ite_true, Option.map_some]
  simp [hdeg p]

/-- Compiled `drop?`: rejection stops at the first occurrence of the coordinate,
and acceptance rebuilds each atom once. -/
def dropCheckedFast (i : Fin (n + 1)) (p : QF (n + 1)) : Option (QF n) :=
  if h : p.absent i = true then some (dropFast i p ((absent_iff i p).mp h)) else none

/-- `drop?` compiles to `dropCheckedFast`. -/
@[csimp] theorem drop?_eq_fast : @drop? = @dropCheckedFast := by
  funext n i p
  unfold drop? dropCheckedFast
  by_cases h : p.degree i = 0
  · rw [dite_eq_left_of_eq_true (eq_true h),
      dite_eq_left_of_eq_true (eq_true ((absent_iff i p).mpr h)), dropFast_eq]
  · rw [dite_eq_right_of_eq_false (eq_false h),
      dite_eq_right_of_eq_false (eq_false (mt (absent_iff i p).mp h))]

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
  | .iff p q => .iff (nnfWith false p) (nnfWith neg q)

/-- Negation normal form, with no negation nodes. A negated biconditional
`¬(p ↔ q)` becomes `p ↔ ¬q`, so each operand is visited once. -/
def nnf (p : QF n) : QF n := nnfWith false p

/-- Expand implication before polarity normalization. -/
def imp (p q : QF n) : QF n := .or (.not p) q

/-- Exact rational evaluation, without quantifying over rationals. -/
def evalRat (p : QF n) (ρ : Fin n → Rat) : Bool :=
  match p with
  | .atom a => a.cmp.evalRat (MvPoly.eval₂ (fun (z : Int) => (z : Rat)) ρ a.p)
  | .tt => true | .ff => false
  | .not p => !p.evalRat ρ
  | .and p q => p.evalRat ρ && q.evalRat ρ
  | .or p q => p.evalRat ρ || q.evalRat ρ
  | .iff p q => p.evalRat ρ == q.evalRat ρ

/-- `evalRat` reading the valuation from a table, which is built when a term
first reads a coordinate and shared after that. -/
def evalRatTab (v : Thunk (Array Rat)) (hv : v.get.size = n) : QF n → Bool
  | .atom a => a.cmp.evalRat
      (MvPoly.eval₂ (fun (z : Int) => (z : Rat)) (fun i => v.get[i.1]'(hv ▸ i.2)) a.p)
  | .tt => true | .ff => false
  | .not p => !evalRatTab v hv p
  | .and p q => evalRatTab v hv p && evalRatTab v hv q
  | .or p q => evalRatTab v hv p || evalRatTab v hv q
  | .iff p q => evalRatTab v hv p == evalRatTab v hv q

/-- Compiled `evalRat`: the valuation is tabulated at most once per call, so a
valuation that is itself computed, such as a prefix extended one coordinate
at a time, is not recomputed at every coordinate of every term, and an
evaluation that reads no coordinate does not call it. -/
def evalRatFast (p : QF n) (ρ : Fin n → Rat) : Bool :=
  evalRatTab (Thunk.mk fun _ => Array.ofFn ρ) Array.size_ofFn p

/-- `evalRat` compiles to `evalRatFast`. -/
@[csimp] theorem evalRat_eq_fast : @evalRat = @evalRatFast := by
  funext n p ρ
  unfold evalRatFast
  induction p with
  | atom a =>
    simp only [evalRat, evalRatTab]
    congr 1; congr 1
    funext i
    exact (Array.getElem_ofFn ..).symm
  | tt => rfl
  | ff => rfl
  | not p ih => simp only [evalRat, evalRatTab, ih]
  | and p q ihp ihq => simp only [evalRat, evalRatTab, ihp, ihq]
  | or p q ihp ihq => simp only [evalRat, evalRatTab, ihp, ihq]
  | iff p q ihp ihq => simp only [evalRat, evalRatTab, ihp, ihq]

end QF

/-- Real quantifier kinds. -/
inductive Quantifier where
  /-- `∃ x : ℝ`. -/
  | existsReal
  /-- `∀ x : ℝ`. -/
  | forallReal
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- A prefix extends the free valuation one last coordinate at a time. -/
inductive Prenex : Nat → Type where
  /-- The quantifier-free matrix over the current coordinates. -/
  | matrix (p : QF n) : Prenex n
  /-- Quantify coordinate `n` of the body, the first coordinate after the free ones;
  binders further in are appended after it. -/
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
  /-- The target coordinate of each source coordinate. -/
  indices : Array Nat
  /-- There is one entry per source coordinate. -/
  size : indices.size = n
  /-- Every entry is a valid target coordinate. -/
  bounds : ∀ i (h : i < indices.size), indices[i] < m

/-- The target of a source coordinate, by constant-time lookup. -/
def IndexMap.get (σ : IndexMap n m) (i : Fin n) : Fin m :=
  ⟨σ.indices[i.val]'(by rw [σ.size]; exact i.isLt),
    σ.bounds i.val (by rw [σ.size]; exact i.isLt)⟩

/-- Tabulate a coordinate map. -/
def IndexMap.ofFn (σ : Fin n → Fin m) : IndexMap n m :=
  { indices := Array.ofFn fun i => (σ i).val
    size := by simp
    bounds := by intro i hi; simp only [Array.getElem_ofFn]; exact (σ ⟨i, by simpa using hi⟩).isLt }

/-- Lookup in a tabulated map is the map itself. -/
theorem IndexMap.get_ofFn (σ : Fin n → Fin m) : (IndexMap.ofFn σ).get = σ := by
  funext i
  apply Fin.ext
  simp [IndexMap.ofFn, IndexMap.get]

/-- Pointwise form of `IndexMap.get_ofFn`. -/
theorem IndexMap.get_ofFn_apply (σ : Fin n → Fin m) (i : Fin n) :
    (IndexMap.ofFn σ).get i = σ i :=
  congrFun (IndexMap.get_ofFn σ) i

namespace QF

/-- Total number of terms over all atom occurrences. -/
def termCount : QF n → Nat
  | .atom a => a.p.terms.size
  | .tt | .ff => 0
  | .not p => p.termCount
  | .and p q | .or p q | .iff p q => p.termCount + q.termCount

/-- Compiled `rename`: when the formula has at least two terms, the coordinate
map is tabulated at most once, at the first coordinate lookup if one occurs, and
the coordinate range is shared by every term, so each term costs one scatter. A
formula with at most one term has no lookup to reuse, so it renames through
`MvPoly.rename` with the map itself. -/
def renameFast (σ : Fin n → Fin m) (p : QF n) : QF m :=
  if p.termCount ≤ 1 then p.map (MvPoly.rename Mono.lex σ) else
  let t : Thunk (IndexMap n m) := Thunk.mk fun _ => IndexMap.ofFn σ
  renameWith (fun i => t.get.get i) (List.finRange n) p
where
  /-- Scatter each term's exponents through `g`, walking the shared `coords`. -/
  renameWith (g : Fin n → Fin m) (coords : List (Fin n)) (p : QF n) : QF m :=
    p.map fun a => MvPoly.ofTerms (a.termsList.map fun x =>
      (coords.foldl (fun acc i => acc.set (g i) (acc[g i] + x.1[i]))
        (Vector.replicate m 0), x.2))

/-- Scattering through `σ` itself over every coordinate is `rename σ`. -/
theorem renameFast.renameWith_eq (σ : Fin n → Fin m) (p : QF n) :
    renameFast.renameWith σ (List.finRange n) p = p.rename σ := by
  unfold rename renameFast.renameWith
  congr 1
  funext a
  rw [MvPoly.rename_eq_impl]
  unfold MvPoly.renameImpl
  simp only [Mono.rename_eq_fast, Mono.renameFast]

/-- `rename` compiles to `renameFast`. -/
@[csimp] theorem rename_eq_fast : @rename = @renameFast := by
  funext n m σ p
  have hg : (fun i => (Thunk.mk fun _ => IndexMap.ofFn σ).get.get i) = σ :=
    funext (IndexMap.get_ofFn_apply σ)
  unfold renameFast
  split
  · rfl
  · simp only [hg]
    exact (renameFast.renameWith_eq σ p).symm

/-- Renaming by the identity map leaves a monomial unchanged. -/
theorem _root_.Hex.RealFormula.Poly.mono_rename_id (a : Mono n) :
    Mono.rename (fun i => i) a = a := by
  have key : ∀ (l : List (Fin n)) (acc : Nat) (j : Fin n), l.Nodup →
      l.foldl (fun acc i => acc + if i = j then a[i] else 0) acc =
        acc + if j ∈ l then a[j] else 0 := by
    intro l
    induction l with
    | nil => intro acc j _; simp
    | cons i is ih =>
      intro acc j hnd
      obtain ⟨hi, hnd⟩ := List.nodup_cons.mp hnd
      rw [List.foldl_cons, ih _ j hnd]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hij, hji]
  apply Vector.ext
  intro j hj
  simp only [Mono.rename, Hex.Vector.getElem_ofFn']
  rw [key _ 0 ⟨j, hj⟩ (List.nodup_finRange n)]
  simp

/-- Renaming by the identity map leaves a formula unchanged. -/
theorem rename_id (p : QF n) : p.rename (fun i => i) = p := by
  have hp : ∀ a : Poly n, MvPoly.rename Mono.lex (fun i => i) a = a := by
    intro a
    apply MvPoly.termsList_inj
    rw [MvPoly.rename_eq_impl, MvPoly.renameImpl]
    simp only [Poly.mono_rename_id]
    rw [show (fun t : Mono n × Int => (t.1, t.2)) = id from rfl, List.map_id]
    exact Poly.termsList_ofTerms_sorted a.sorted a.nonzero
  induction p with
  | atom a => simp only [rename, map, hp]
  | tt | ff => rfl
  | not p ih => simp only [rename, map] at ih ⊢; rw [ih]
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    simp only [rename, map] at ihp ihq ⊢; rw [ihp, ihq]

/-- Compiled `moveLast`: the last coordinate is already in place. -/
def moveLastFast (i : Fin (n + 1)) (p : QF (n + 1)) : QF (n + 1) :=
  if i.val = n then p else rename (exchange i ⟨n, Nat.lt_succ_self n⟩) p

/-- `moveLast` compiles to `moveLastFast`. -/
@[csimp] theorem moveLast_eq_fast : @moveLast = @moveLastFast := by
  funext n i p
  unfold moveLast moveLastFast
  split
  · rename_i h
    have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h
    subst hi
    have he : exchange (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ⟨n, Nat.lt_succ_self n⟩ =
        fun k => k := by
      funext k; unfold exchange; split <;> simp_all
    rw [he, rename_id]
  · rfl

end QF

/-- A free-coordinate map shifted past `d` appended binders, which keep their
offset from the free arity. -/
def shift (σ : Fin n → Fin m) (d : Nat) (i : Fin (n + d)) : Fin (m + d) :=
  if h : i.val < n then (σ ⟨i.val, h⟩).castAdd d else ⟨i.val - n + m, by omega⟩

/-- Shifting past no binders is the original map. -/
theorem shift_zero (σ : Fin n → Fin m) : shift σ 0 = σ := by
  funext i
  simp [shift]

/-- Shifting past one more binder extends the shifted map by that binder. -/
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

/-- Compile prefix renaming: walk the prefix counting binders, then rename the
matrix once by the shifted map through `QF.rename`, whose compiled form decides
whether to tabulate it. -/
def Prenex.renameFast (σ : Fin n → Fin m) (p : Prenex n) : Prenex m :=
  go σ 0 p
where
  /-- Rename the matrix under `d` binders by the map shifted past them. -/
  go {n m : Nat} (σ : Fin n → Fin m) (d : Nat) : Prenex (n + d) → Prenex (m + d)
    | .matrix p => .matrix (p.rename (shift σ d))
    | .quant q p => .quant q (go σ (d + 1) p)

/-- Under `d` binders, `go` renames by the map shifted past them. -/
theorem Prenex.renameFast.go_correct (σ : Fin n → Fin m) (d : Nat) (p : Prenex (n + d)) :
    renameFast.go σ d p = p.rename (shift σ d) := by
  induction d, p using renameFast.go.induct with
  | case1 d p => simp only [renameFast.go, rename]
  | case2 d q p ih => simp only [renameFast.go, rename, ih, shift_succ]

/-- `Prenex.rename` compiles to `Prenex.renameFast`. -/
@[csimp] theorem Prenex.rename_eq_fast : @Prenex.rename = @Prenex.renameFast := by
  funext n m σ p
  rw [renameFast, renameFast.go_correct, shift_zero]

end Hex.RealFormula
