/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Packed
public import HexGroebnerTheory.Refines.Sort
public import HexGroebnerTheory.Refines.TableRuntime
public import HexGroebnerTheory.Refines.Normalize.Intern
import all HexGroebner.Polynomial
import all HexGroebner.Runtime
import all HexGroebnerTheory.Refines.Packed
import all HexGroebnerTheory.Refines.Sort

@[expose] public section

/-!
# Input normalization

`Polynomial.normalize` validates a raw interchange polynomial, interns its
exponent vectors, sums the coefficients of repeated monomials modulo `p` in a
hash map, drops zero sums, sorts the surviving identifiers and appends the
terms. On a valid table and valid raw input (`RawValid`):

- both outcomes leave the support scratch unchanged;
- a success leaves a valid extension of the table and returns a `Canonical`
  polynomial denoting `denoteRaw context raw`, the sum of the raw terms with
  repeated monomials summed (`normalize_ok`);
- a failure also leaves a valid extension of the table and is a `Failure`:
  work, packed-byte or monomial exhaustion, or one of the representation caps
  `.exponent`, `.degree`, `.index`, `.address`. It is never `.arity` or
  `.coefficient`, and never an internal `.storage` error. An `.exponent`
  failure has a witness: a term with a nonzero coefficient and an exponent
  above `2^32 - 1` (`normalize_error`).

The term loop keeps the coefficient map's denotation (`Normalize.denoteMap`,
a sum over the table's identifiers) equal to the denotation of the terms read
so far; the final loop appends the sorted keys, whose denotation is the same
sum by `denotePoly_append`.
-/

noncomputable section

open Hex.Groebner

namespace HexGroebnerTheory.Refines.Normalize

/-- Outcome of a computation step: a success satisfying `P` or a failure satisfying `E`. -/
def Outcome {α : Type} (P : α → Workspace → Prop) (E : ComputeError → Workspace → Prop) :
    Except ComputeError α × Workspace → Prop
  | (.ok a, s) => P a s
  | (.error e, s) => E e s

theorem outcome_bind {α β : Type} {x : Computation α} {f : α → Computation β} {s : Workspace}
    {P : α → Workspace → Prop} {Q : β → Workspace → Prop} {E : ComputeError → Workspace → Prop}
    (hx : Outcome P E (x.run.run s)) (hf : ∀ a s', P a s' → Outcome Q E ((f a).run.run s')) :
    Outcome Q E ((x >>= f).run.run s) := by
  rw [run_bind]
  revert hx
  rcases x.run.run s with ⟨_ | a, s'⟩
  · exact id
  · exact hf a s'

/-- Induction over a `for` loop on `[start:start+len]` whose body never breaks. -/
theorem forIn_range' {β : Type} (f : Nat → β → Computation (ForInStep β))
    (P : Nat → β → Workspace → Prop) (E : ComputeError → Workspace → Prop) (start len : Nat)
    (b : β) (s : Workspace) (h0 : P start b s)
    (hstep : ∀ a b s, start ≤ a → a < start + len → P a b s →
      Outcome (fun r s' => ∃ b', r = .yield b' ∧ P (a + 1) b' s') E ((f a b).run.run s)) :
    Outcome (P (start + len)) E ((forIn (List.range' start len) b f).run.run s) := by
  induction len generalizing start b s with
  | zero => exact h0
  | succ len ih =>
    rw [List.range'_succ, List.forIn_cons]
    refine outcome_bind (hstep start b s (Nat.le_refl _) (by omega) h0) ?_
    rintro r s' ⟨b', rfl, hb'⟩
    rw [show start + (len + 1) = (start + 1) + len by omega]
    exact ih (start + 1) b' s' hb' fun a b s h1 h2 h => hstep a b s (by omega) (by omega) h

/-- The exponent conversion loop: every exponent fits in 32 bits, or the loop throws. -/
theorem exponents_run (f : Nat → Array UInt64 → Computation (ForInStep (Array UInt64)))
    (hf : ∀ e acc s, (f e acc).run.run s = if e > 4294967295 then
      (.error (.representation .exponent), s) else (.ok (.yield (acc.push e.toUInt64)), s))
    (xs : Array Nat) (acc : Array UInt64) (s : Workspace) :
    (forIn xs acc f).run.run s = if ∀ e ∈ xs.toList, e ≤ 4294967295 then
      (.ok (acc ++ xs.map (·.toUInt64)), s) else (.error (.representation .exponent), s) := by
  rw [← Array.forIn_toList]
  obtain ⟨l, rfl⟩ : ∃ l : List Nat, xs = l.toArray := ⟨xs.toList, by simp⟩
  simp only [List.map_toArray]
  induction l generalizing acc with
  | nil => simp; rfl
  | cons e l ih =>
    rw [List.forIn_cons, run_bind, hf]
    by_cases he : e > 4294967295
    · simp only [he, ite_true]
      simp only [List.mem_cons, forall_eq_or_imp]
      have : ¬ (e ≤ 4294967295 ∧ ∀ a ∈ l, a ≤ 4294967295) := fun h => by omega
      rw [ite_eq_right this]
    · simp only [he, ite_false]
      rw [ih]
      simp only [List.mem_cons, forall_eq_or_imp]
      by_cases hl : ∀ x ∈ l, x ≤ 4294967295
      · have h2 : e ≤ 4294967295 ∧ ∀ a ∈ l, a ≤ 4294967295 := ⟨by omega, hl⟩
        rw [ite_eq_left hl, ite_eq_left h2]
        congr 2
        apply Array.ext'; simp
      · have h2 : ¬ (e ≤ 4294967295 ∧ ∀ a ∈ l, a ≤ 4294967295) := fun h => hl h.2
        rw [ite_eq_right hl, ite_eq_right h2]


/-- Sum of two canonical residues modulo the field prime, as `normalize` computes it. -/
def addMod (field : PrimeField) (a c : UInt64) : UInt64 :=
  if a + c ≥ field.modulus then a + c - field.modulus else a + c

/-- Coefficient-map update for one input term: add `c` to the coefficient stored at `id`,
removing the entry when the sum vanishes. -/
def add (field : PrimeField) (M : Std.HashMap Nat UInt64) (id : Nat) (c : UInt64) :
    Std.HashMap Nat UInt64 :=
  if addMod field (M[id]?.getD 0) c == 0 then M.erase id else M.insert id (addMod field (M[id]?.getD 0) c)

/-- The conversion loop of one term's exponents. -/
def convert (e : Nat) (acc : Array UInt64) : Computation (ForInStep (Array UInt64)) :=
  if e > 4294967295 then throw (.representation .exponent) else pure (.yield (acc.push e.toUInt64))

/-- The body of the term loop of `normalize`. -/
def body (context : Context) (limits : Limits) (index : Nat) (raw : RawPolynomial) (term : Nat)
    (M : Std.HashMap Nat UInt64) : Computation (ForInStep (Std.HashMap Nat UInt64)) :=
  if raw[term]!.exponents.size != context.variables then throw (.arity index term) else
  if raw[term]!.coefficient ≥ context.field.modulus then throw (.coefficient index term) else
  if raw[term]!.coefficient != 0 then do
    let exps ← forIn raw[term]!.exponents (Array.emptyWithCapacity context.variables) convert
    let id ← Computation.intern limits exps
    pure (.yield (add context.field M id raw[term]!.coefficient))
  else pure (.yield M)

theorem normalize_eq (context : Context) (limits : Limits) (index : Nat) (raw : RawPolynomial) :
    Polynomial.normalize context limits index raw = (do
      Computation.spend limits (raw.size * (context.variables + 1))
      let M ← forIn (List.range' 0 raw.size) ∅ (body context limits index raw)
      let ids ← Computation.sort context limits (M.toArray.map Prod.fst)
      Computation.allocate limits (ids.size * (4 + context.field.width.bytes))
      forIn ids {} fun id p => pure (.yield (Refines.append context.field p id M[id]!))) := by
  simp only [Polynomial.normalize, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, bind_pure]
  rfl


section Map
variable {field : PrimeField}

theorem modulus_pos (field : PrimeField) : 0 < field.modulus.toNat :=
  (fieldPrime field).pos

theorem addMod_toNat {a c : UInt64} (ha : a < field.modulus) (hc : c < field.modulus) :
    (addMod field a c).toNat = (a.toNat + c.toNat) % field.modulus.toNat := by
  have ha' := UInt64.lt_iff_toNat_lt.mp ha
  have hc' := UInt64.lt_iff_toNat_lt.mp hc
  have hb := field.bound
  have hac : (a + c).toNat = a.toNat + c.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  unfold addMod
  split
  · rename_i h
    have h' := UInt64.le_iff_toNat_le.mp h
    rw [UInt64.toNat_sub_of_le _ _ h, hac]
    rw [hac] at h'
    rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]
  · rename_i h
    have h' : ¬ field.modulus.toNat ≤ (a + c).toNat := fun e => h (UInt64.le_iff_toNat_le.mpr e)
    rw [hac] at h' ⊢
    rw [Nat.mod_eq_of_lt (by omega)]

theorem addMod_lt {a c : UInt64} (ha : a < field.modulus) (hc : c < field.modulus) :
    addMod field a c < field.modulus := by
  rw [UInt64.lt_iff_toNat_lt, addMod_toNat ha hc]
  exact Nat.mod_lt _ (modulus_pos field)

theorem addMod_cast {a c : UInt64} (ha : a < field.modulus) (hc : c < field.modulus) :
    ((addMod field a c).toNat : ZMod field.modulus.toNat) = a.toNat + c.toNat := by
  rw [addMod_toNat ha hc, ZMod.natCast_mod, Nat.cast_add]

theorem getElem?_add (M : Std.HashMap Nat UInt64) (id : Nat) (c : UInt64) (j : Nat) :
    (add field M id c)[j]? = if j = id then
      (if addMod field (M[id]?.getD 0) c = 0 then none else some (addMod field (M[id]?.getD 0) c))
    else M[j]? := by
  unfold add
  by_cases hj : j = id
  · subst hj
    by_cases h0 : addMod field (M[j]?.getD 0) c = 0
    · simp [h0]
    · simp [h0]
  · have : (id == j) = false := by simpa using Ne.symm hj
    split <;> simp [Std.HashMap.getElem?_erase, Std.HashMap.getElem?_insert, this]

/-- Every stored coefficient is a nonzero canonical residue at a valid identifier. -/
def Bounded (field : PrimeField) (T : MonomialTable) (M : Std.HashMap Nat UInt64) : Prop :=
  ∀ id c, M[id]? = some c → id < T.count ∧ c ≠ 0 ∧ c < field.modulus

theorem Bounded.getD_lt {T : MonomialTable} {M : Std.HashMap Nat UInt64} (h : Bounded field T M)
    (id : Nat) : M[id]?.getD 0 < field.modulus := by
  cases hM : M[id]? with
  | none => exact UInt64.lt_iff_toNat_lt.mpr (by simpa using modulus_pos field)
  | some c => exact (h id c hM).2.2

theorem Bounded.getD_eq {T : MonomialTable} {M : Std.HashMap Nat UInt64} (h : Bounded field T M)
    {id : Nat} (hid : T.count ≤ id) : M[id]?.getD 0 = 0 := by
  cases hM : M[id]? with
  | none => rfl
  | some c => exact absurd (h id c hM).1 (by omega)

theorem Bounded.add {T : MonomialTable} {M : Std.HashMap Nat UInt64} (h : Bounded field T M)
    {id : Nat} (hid : id < T.count) {c : UInt64} (hc : c < field.modulus) :
    Bounded field T (Normalize.add field M id c) := by
  intro j d hj
  rw [getElem?_add] at hj
  split at hj
  · subst j
    split at hj
    · cases hj
    · cases hj; exact ⟨hid, ‹_›, addMod_lt (h.getD_lt id) hc⟩
  · exact h j d hj

theorem Bounded.extend {T T' : MonomialTable} {M : Std.HashMap Nat UInt64} (h : Bounded field T M)
    (hx : Extends T T') : Bounded field T' M := fun id c hM =>
  let ⟨a, b, d⟩ := h id c hM
  ⟨Nat.lt_of_lt_of_le a hx.count, b, d⟩

end Map

section Denote
variable (context : Context)

/-- The polynomial stored in a coefficient map over the identifiers of a table. -/
def denoteMap (T : MonomialTable) (M : Std.HashMap Nat UInt64) :
    MvPolynomial (Fin context.variables) (ZMod context.field.modulus.toNat) :=
  ∑ j ∈ Finset.range T.count,
    MvPolynomial.monomial (mono T context.variables j) ((M[j]?.getD 0).toNat : ZMod _)

theorem denoteMap_empty (T : MonomialTable) : denoteMap context T ∅ = 0 := by
  simp [denoteMap]

theorem mono_extend {T T' : MonomialTable} (hT : T.arity = context.variables) (hx : Extends T T')
    {j : Nat} (hj : j < T.count) : mono T' context.variables j = mono T context.variables j := by
  simp only [mono, vec]
  congr 2
  funext i
  rw [hx.exponent _ hj i (by rw [hT]; exact i.isLt)]

theorem denoteMap_extend {T T' : MonomialTable} (hT : T.arity = context.variables) (hx : Extends T T')
    {M : Std.HashMap Nat UInt64} (hM : Bounded context.field T M) :
    denoteMap context T' M = denoteMap context T M := by
  unfold denoteMap
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hx.count)]
  · exact Finset.sum_congr rfl fun j hj => by
      rw [mono_extend context hT hx (Finset.mem_range.mp hj)]
  · intro j _ hj
    rw [hM.getD_eq (by simpa using hj)]
    simp

theorem denoteMap_add {T : MonomialTable} {M : Std.HashMap Nat UInt64}
    (hM : Bounded context.field T M) {id : Nat} (hid : id < T.count) {c : UInt64}
    (hc : c < context.field.modulus) :
    denoteMap context T (add context.field M id c) = denoteMap context T M +
      MvPolynomial.monomial (mono T context.variables id) (c.toNat : ZMod _) := by
  unfold denoteMap
  have : ∀ j ∈ Finset.range T.count,
      MvPolynomial.monomial (mono T context.variables j)
        (((add context.field M id c)[j]?.getD 0).toNat : ZMod context.field.modulus.toNat) =
      MvPolynomial.monomial (mono T context.variables j) ((M[j]?.getD 0).toNat : ZMod _) +
        if j = id then MvPolynomial.monomial (mono T context.variables id) (c.toNat : ZMod _)
        else 0 := by
    intro j _
    rw [getElem?_add]
    by_cases hj : j = id
    · subst j
      have hcast := addMod_cast (hM.getD_lt id) hc
      simp only [ite_true]
      rw [← map_add, ← hcast]
      split
      · rename_i h0; rw [h0]; rfl
      · rfl
    · simp [hj]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [hid]

end Denote


section Terms
variable (context : Context)

/-- A term of the raw input denotes its monomial with its coefficient cast into the field. -/
theorem denote_take_succ (raw : RawPolynomial) {k : Nat} (hk : k < raw.size) :
    denote context ((terms raw).take (k + 1)) = denote context ((terms raw).take k) +
      MvPolynomial.monomial
        (HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono context.variables raw[k].exponents.toList))
        (raw[k].coefficient.toNat : ZMod context.field.modulus.toNat) := by
  have hk' : k < (terms raw).length := by simpa [terms] using hk
  rw [List.take_add_one, List.getElem?_eq_getElem hk', denote_eq_sum, denote_eq_sum]
  simp [terms, List.sum_append]

theorem denote_terms (raw : RawPolynomial) :
    denote context ((terms raw).take raw.size) = denoteRaw context raw := by
  rw [denoteRaw, List.take_of_length_le (by simp [terms])]

end Terms

/-- Some term with a nonzero coefficient has an exponent above `2^32 - 1`, the packed cap. -/
def ExponentOverflow (raw : RawPolynomial) : Prop :=
  ∃ t ∈ raw, t.coefficient ≠ 0 ∧ ∃ x ∈ t.exponents, 4294967295 < x

/-- The failures `normalize` can report on valid input: work, packed-byte or monomial
exhaustion, and the representation caps on exponents (`2^32 - 1`), total degrees
(`2^64`), identifiers (`2^32 - 1`) and addressable allocations. -/
def Failure : ComputeError → Prop
  | .exhausted r => r = .work ∨ r = .packedBytes ∨ r = .monomials
  | .representation m => m = .exponent ∨ m = .degree ∨ m = .index ∨ m = .address
  | _ => False

theorem run_intern_error {s s' : Workspace} {n : Nat} (h : TableValid s.table n) (limits : Limits)
    {values : Array UInt64} (hs : values.size = n)
    (hv : ∀ i < values.size, values[i]! ≤ 4294967295) {e : ComputeError}
    (hr : (Computation.intern limits values).run.run s = (.error e, s')) :
    Failure e ∧ e ≠ .representation .exponent := by
  have hw := Table.same_work s.table s.statistics.work
  simp only [Computation.intern, Computation.tableResult, ExceptT.run, ExceptT.mk, StateT.run] at hr
  generalize hI : MonomialTable.internOwned _ values _ _ _ = r at hr
  cases hres : r.result with
  | ok id => rw [hres] at hr; cases hr
  | error f =>
    rw [hres] at hr
    cases hr
    have := intern_failure (hw.valid h) hs hv _ _ _ (hI ▸ hres)
    revert this
    cases f.error <;> simp [InternFailure, Computation.tableError, Failure]


/-- Invariant of the term loop after the first `k` terms: a valid extension of the starting
table and a coefficient map of nonzero canonical residues denoting those terms. -/
private structure Inv (context : Context) (T0 : MonomialTable) (U : SupportWorkspace) (raw : RawPolynomial) (k : Nat)
    (M : Std.HashMap Nat UInt64) (s : Workspace) : Prop where
  valid : TableValid s.table context.variables
  extend : Extends T0 s.table
  scratch : s.support = U
  bounded : Bounded context.field s.table M
  denote : denoteMap context s.table M = denote context ((terms raw).take k)

/-- Failure postcondition: a valid extension of the starting table and a failure in
`Failure`, where an exponent failure has an `ExponentOverflow` witness. -/
def ErrorPost (context : Context) (T0 : MonomialTable) (U : SupportWorkspace) (raw : RawPolynomial) (e : ComputeError)
    (s : Workspace) : Prop :=
  TableValid s.table context.variables ∧ Extends T0 s.table ∧ s.support = U ∧ Failure e ∧
    (e = .representation .exponent → ExponentOverflow raw)

theorem convert_run (e : Nat) (acc : Array UInt64) (s : Workspace) :
    (convert e acc).run.run s = if e > 4294967295 then
      (.error (.representation .exponent), s) else (.ok (.yield (acc.push e.toUInt64)), s) := by
  unfold convert; split <;> rfl

theorem ofValues_convert {n : Nat} {xs : Array Nat} (hs : xs.size = n)
    (hx : ∀ e ∈ xs.toList, e ≤ 4294967295) :
    ofValues n (Array.emptyWithCapacity n ++ xs.map (·.toUInt64)) =
      Hex.MvPoly.Kernel.mono n xs.toList := by
  subst hs
  apply Vector.ext
  intro i hi
  simp only [ofValues, Hex.MvPoly.Kernel.mono, Hex.Vector.getElem_ofFn' _ i hi,
    Array.emptyWithCapacity_eq, Array.empty_append]
  rw [getElem!_pos _ i (by simpa using hi), Array.getElem_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using hi)]
  have := hx xs[i] (by simp)
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
  simp

theorem convert_bound {n : Nat} {xs : Array Nat} (hx : ∀ e ∈ xs.toList, e ≤ 4294967295) :
    ∀ i < (Array.emptyWithCapacity n ++ xs.map (fun x : Nat => x.toUInt64)).size,
      (Array.emptyWithCapacity n ++ xs.map (fun x : Nat => x.toUInt64))[i]! ≤ 4294967295 := by
  intro i hi
  simp only [Array.emptyWithCapacity_eq, Array.empty_append, Array.size_map] at hi ⊢
  rw [getElem!_pos _ i (by simpa using hi), Array.getElem_map]
  have := hx xs[i] (by simp)
  rw [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by
    simp only [UInt64.size]; omega)]
  simpa using this

private theorem body_run (context : Context) (limits : Limits) (index : Nat) {raw : RawPolynomial}
    (hraw : RawValid context raw) {T0 : MonomialTable} {U : SupportWorkspace} {k : Nat} (hk : k < raw.size)
    {M : Std.HashMap Nat UInt64} {s : Workspace} (hinv : Inv context T0 U raw k M s) :
    Outcome (fun r s' => ∃ M', r = .yield M' ∧ Inv context T0 U raw (k + 1) M' s')
      (ErrorPost context T0 U raw) ((body context limits index raw k M).run.run s) := by
  have ht : raw[k]! = raw[k] := getElem!_pos raw k hk
  obtain ⟨hsize, hcoef⟩ := hraw raw[k] (Array.getElem_mem hk)
  unfold body
  rw [ht]
  have hge : ¬ raw[k].coefficient ≥ context.field.modulus := UInt64.not_le.mpr hcoef
  simp only [show (raw[k].exponents.size != context.variables) = false by simpa using hsize,
    Bool.false_eq_true, ite_false]
  rw [ite_eq_right hge]
  by_cases h0 : raw[k].coefficient = 0
  · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ite_false]
    refine ⟨M, rfl, hinv.valid, hinv.extend, hinv.scratch, hinv.bounded, ?_⟩
    rw [denote_take_succ context raw hk, ← hinv.denote, h0]
    simp
  · simp only [show (raw[k].coefficient != 0) = true by simpa using h0, ite_true]
    rw [run_bind, exponents_run convert convert_run]
    by_cases hx : ∀ e ∈ raw[k].exponents.toList, e ≤ 4294967295
    · rw [ite_eq_left hx]
      dsimp only
      rw [run_bind]
      have hI := Table.run_intern hinv.valid limits
        (Array.emptyWithCapacity context.variables ++ raw[k].exponents.map (fun x : Nat => x.toUInt64))
      have hv : ∀ i < (Array.emptyWithCapacity context.variables ++
          raw[k].exponents.map (fun x : Nat => x.toUInt64)).size,
          (Array.emptyWithCapacity context.variables ++
            raw[k].exponents.map (fun x : Nat => x.toUInt64))[i]! ≤ 4294967295 := by
        exact convert_bound hx
      have hs : (Array.emptyWithCapacity context.variables ++
          raw[k].exponents.map (fun x : Nat => x.toUInt64)).size = context.variables := by
        simp [hsize]
      revert hI
      generalize hr : (Computation.intern limits _).run.run s = r
      rcases r with ⟨_ | id, s'⟩
      · rintro ⟨hv', hx', hsu, -⟩
        obtain ⟨hf, hne⟩ := run_intern_error hinv.valid limits hs hv hr
        exact ⟨hv', hinv.extend.trans hx', hsu.trans hinv.scratch, hf, fun h => absurd h hne⟩
      · rintro ⟨hv', hx', hsu, -, hid⟩
        obtain ⟨-, hlt, hvec, -⟩ := hid id rfl
        refine ⟨_, rfl, hv', hinv.extend.trans hx', hsu.trans hinv.scratch, (hinv.bounded.extend hx').add hlt hcoef, ?_⟩
        rw [denoteMap_add context (hinv.bounded.extend hx') hlt hcoef,
          denoteMap_extend context hinv.valid.arity hx' hinv.bounded, hinv.denote,
          denote_take_succ context raw hk, mono, hvec, ofValues_convert hsize hx]
    · rw [ite_eq_right hx]
      refine ⟨hinv.valid, hinv.extend, hinv.scratch, Or.inl rfl, fun _ => ⟨raw[k], Array.getElem_mem hk, h0, ?_⟩⟩
      simp only [not_forall, not_le] at hx
      obtain ⟨x, hxm, hxl⟩ := hx
      exact ⟨x, by simpa using hxm, hxl⟩


theorem getElem!_eq (M : Std.HashMap Nat UInt64) (id : Nat) : M[id]! = M[id]?.getD 0 := by
  rw [Std.HashMap.getElem!_eq_getD_default, Std.HashMap.getD_eq_getD_getElem?]; rfl

/-- The coefficient map denotes the sum of its entries, summed over `M.keys`. -/
theorem denoteMap_keys (context : Context) {T : MonomialTable} {M : Std.HashMap Nat UInt64}
    (hM : Bounded context.field T M) :
    (M.keys.map fun id => MvPolynomial.monomial (mono T context.variables id)
      ((M[id]!).toNat : ZMod context.field.modulus.toNat)).sum = denoteMap context T M := by
  simp only [getElem!_eq]
  rw [← List.sum_toFinset _ M.nodup_keys, denoteMap]
  apply Finset.sum_subset
  · intro j hj
    rw [List.mem_toFinset, Std.HashMap.mem_keys] at hj
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Std.HashMap.isSome_getElem?_iff_mem.mpr hj)
    exact Finset.mem_range.mpr (hM j c hc).1
  · intro j _ hj
    rw [List.mem_toFinset, Std.HashMap.mem_keys] at hj
    rw [Std.HashMap.getElem?_eq_none hj]
    simp

theorem canonical_empty (context : Context) (T : MonomialTable) :
    Canonical context T {} where
  support := by rw [size_empty]; rfl
  coefficients := by rw [size_empty, Nat.mul_zero]; rfl
  ids i hi := absurd hi (by rw [size_empty]; omega)
  nonzero i hi := absurd hi (by rw [size_empty]; omega)
  residue i hi := absurd hi (by rw [size_empty]; omega)
  decreasing i j _ hj := absurd hj (by rw [size_empty]; omega)

/-- Appending terms in strictly decreasing order below every stored monomial keeps a
polynomial canonical and adds their monomials. -/
private theorem fold_spec (context : Context) {T : MonomialTable} (hT : T.arity = context.variables)
    (hcount : T.count ≤ 4294967295) (c : Nat → UInt64) :
    ∀ (l : List Nat) (p : Hex.Groebner.Polynomial), Canonical context T p →
      (∀ id ∈ l, id < T.count ∧ c id ≠ 0 ∧ c id < context.field.modulus) →
      l.Pairwise (fun a b => (order context).toSyn (mono T context.variables b) <
        (order context).toSyn (mono T context.variables a)) →
      (∀ id ∈ l, ∀ i < p.size, (order context).toSyn (mono T context.variables id) <
        (order context).toSyn (mono T context.variables (p.monomial i))) →
      Canonical context T (l.foldl (fun p id => Refines.append context.field p id (c id)) p) ∧
        denotePoly context T (l.foldl (fun p id => Refines.append context.field p id (c id)) p) =
          denotePoly context T p + (l.map fun id => MvPolynomial.monomial
            (mono T context.variables id) ((c id).toNat : ZMod context.field.modulus.toNat)).sum
  | [], p, hp, _, _, _ => ⟨hp, by simp⟩
  | id :: l, p, hp, hl, hpw, hbelow => by
    obtain ⟨hid, h0, hc⟩ := hl id (List.mem_cons_self ..)
    have hid32 : id < 2 ^ 32 := by omega
    have hp' := hp.append hid hid32 h0 hc (hbelow id (List.mem_cons_self ..))
    have hs := hp.shape
    rw [List.pairwise_cons] at hpw
    obtain ⟨hcan, hden⟩ := fold_spec context hT hcount c l _ hp'
      (fun j hj => hl j (List.mem_cons_of_mem _ hj)) hpw.2 (fun j hj i hi => by
        rw [size_append] at hi
        rcases Nat.lt_or_ge i p.size with h | h
        · rw [monomial_append_lt _ _ _ _ h]
          exact hbelow j (List.mem_cons_of_mem _ hj) i h
        · rw [show i = p.size by omega, monomial_append_self _ _ hs.support hid32]
          exact hpw.1 j hj)
    refine ⟨hcan, ?_⟩
    rw [List.foldl_cons, hden, denotePoly_append context hT hs hid32 hc, List.map_cons,
      List.sum_cons, add_assoc]

theorem allocate_run (limits : Limits) (amount : Nat) (s : Workspace) :
    (Computation.allocate limits amount).run.run s =
      if s.statistics.allocatedBytes + amount + s.table.bytes > limits.packedBytes then
        (.error (.exhausted .packedBytes), s)
      else if amount ≥ USize.size then (.error (.representation .address), s)
      else (.ok (), { s with statistics.allocatedBytes := s.statistics.allocatedBytes + amount }) := by
  simp only [Computation.allocate, run_bind, run_get, run_ite', run_throw, run_set]

theorem allocate_error {limits : Limits} {amount : Nat} {s s' : Workspace} {e : ComputeError}
    (h : (Computation.allocate limits amount).run.run s = (.error e, s')) :
    (e = .exhausted .packedBytes ∨ e = .representation .address) ∧ s' = s := by
  rw [allocate_run] at h
  split at h
  · cases h; exact ⟨Or.inl rfl, rfl⟩
  · split at h
    · cases h; exact ⟨Or.inr rfl, rfl⟩
    · cases h

theorem allocate_ok {limits : Limits} {amount : Nat} {s s' : Workspace} {u : Unit}
    (h : (Computation.allocate limits amount).run.run s = (.ok u, s')) :
    s'.table = s.table ∧ s'.support = s.support := by
  rw [allocate_run] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩

theorem sort_error {context : Context} {limits : Limits} {ids : Array Nat} {s s' : Workspace}
    {e : ComputeError} (h : (Computation.sort context limits ids).run.run s = (.error e, s')) :
    e = .exhausted .work ∧ s' = s := by
  rw [sort_run] at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h


private theorem fail_of_eq {context : Context} {T0 : MonomialTable} {U : SupportWorkspace} {raw : RawPolynomial} {s : Workspace}
    (hv : TableValid s.table context.variables) (hx : Extends T0 s.table) (hu : s.support = U)
    {e : ComputeError}
    (he : Failure e) (hne : e ≠ .representation .exponent) : ErrorPost context T0 U raw e s :=
  ⟨hv, hx, hu, he, fun h => absurd h hne⟩

/-- `normalize` on a valid table and valid raw input: success returns a canonical
polynomial with the raw denotation in a valid extension of the table; failure is a
`Failure` and also leaves a valid extension. The support scratch is unchanged either way. -/
theorem spec (context : Context) (limits : Limits) (index : Nat) {raw : RawPolynomial}
    (hraw : RawValid context raw) {s : Workspace} (hT : TableValid s.table context.variables) :
    Outcome (fun p s' => TableValid s'.table context.variables ∧ Extends s.table s'.table ∧
        s'.support = s.support ∧ Canonical context s'.table p ∧
        denotePoly context s'.table p = denoteRaw context raw)
      (ErrorPost context s.table s.support raw) ((Polynomial.normalize context limits index raw).run.run s) := by
  rw [normalize_eq]
  refine outcome_bind (P := fun _ s1 => s1.table = s.table ∧ s1.support = s.support) ?_ ?_
  · rw [spend_run]
    split
    · exact fail_of_eq hT (Extends.refl _) rfl (Or.inl rfl) (by simp)
    · exact ⟨rfl, rfl⟩
  rintro - s1 ⟨hs1, hu1⟩
  refine outcome_bind (P := fun M s2 => Inv context s.table s.support raw raw.size M s2) ?_ ?_
  · have h0 : Inv context s.table s.support raw 0 ∅ s1 :=
      ⟨hs1 ▸ hT, hs1 ▸ Extends.refl _, hu1, fun id c h => by simp at h, by
        rw [denoteMap_empty, List.take_zero, denote_eq_sum]; rfl⟩
    have := forIn_range' (body context limits index raw)
      (fun k M w => Inv context s.table s.support raw k M w) (ErrorPost context s.table s.support raw) 0 raw.size ∅ s1 h0
      fun a M w _ ha hinv => body_run context limits index hraw (by omega) hinv
    simpa using this
  intro M s2 hinv
  rw [run_bind]
  generalize hr : (Computation.sort context limits (M.toArray.map Prod.fst)).run.run s2 = r
  rcases r with ⟨e | ids, s3⟩
  · obtain ⟨rfl, rfl⟩ := sort_error hr
    exact fail_of_eq hinv.valid hinv.extend hinv.scratch (Or.inl rfl) (by simp)
  obtain ⟨hids, rfl⟩ := sort_ok hr
  dsimp only
  rw [run_bind]
  generalize ha : (Computation.allocate limits _).run.run _ = r at *
  rcases r with ⟨e | u, s4⟩
  · obtain ⟨he, rfl⟩ := allocate_error ha
    rcases he with rfl | rfl
    · exact fail_of_eq hinv.valid hinv.extend hinv.scratch (Or.inr (Or.inl rfl)) (by simp)
    · exact fail_of_eq hinv.valid hinv.extend hinv.scratch (Or.inr (Or.inr (Or.inr rfl))) (by simp)
  obtain ⟨h4, h5⟩ := allocate_ok ha
  dsimp only
  rw [Array.forIn_pure_yield_eq_foldl, run_pure, ← Array.foldl_toList]
  have h4 : s4.table = s2.table := h4
  have h5 : s4.support = s2.support := h5
  have hcoh := hinv.valid.coherent
  have hkeys : (M.toArray.map Prod.fst).toList = M.keys := by simp
  have hperm : ids.toList.Perm M.keys := hkeys ▸ sort_perm hcoh hr
  have hmem : ∀ id ∈ ids.toList, id < s2.table.count ∧ M[id]! ≠ 0 ∧
      M[id]! < context.field.modulus := fun id hid => by
    have : id ∈ M := Std.HashMap.mem_keys.mp (hperm.subset hid)
    exact hinv.bounded id _ (Std.HashMap.getElem?_eq_some_getElem! this)
  have hlt : ∀ id ∈ (M.toArray.map Prod.fst).toList, id < s2.table.count := fun id hid =>
    (hmem id (hperm.symm.subset (hkeys ▸ hid))).1
  have hdist := nodup_vec hcoh hlt (hkeys ▸ M.nodup_keys)
  have hpw : ids.toList.Pairwise (fun a b => (order context).toSyn (mono s2.table context.variables b) <
      (order context).toSyn (mono s2.table context.variables a)) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [Array.getElem_toList]
    exact sort_decreasing hcoh hr hdist hij (by simpa using hj)
  obtain ⟨hcan, hden⟩ := fold_spec context hinv.valid.arity hinv.valid.count (fun id => M[id]!)
    ids.toList {} (canonical_empty context _) hmem hpw (fun _ _ i hi => absurd hi (by rw [size_empty]; omega))
  refine ⟨h4 ▸ hinv.valid, h4 ▸ hinv.extend, h5.trans hinv.scratch, h4 ▸ hcan, ?_⟩
  rw [h4, hden, denotePoly_empty, zero_add, (hperm.map _).sum_eq, denoteMap_keys context hinv.bounded,
    hinv.denote, denote_terms]

end HexGroebnerTheory.Refines.Normalize

end

namespace HexGroebnerTheory.Refines
open Hex.Groebner

/-- A successful `normalize` from a valid table on valid raw input returns a canonical
polynomial in a valid extension of the table, with the support scratch unchanged, denoting the raw input: the sum of its terms,
repeated monomials summed modulo `p`. -/
theorem normalize_ok {context : Context} {limits : Limits} {index : Nat} {raw : RawPolynomial}
    {s s' : Workspace} {p : Hex.Groebner.Polynomial}
    (hT : TableValid s.table context.variables) (hraw : RawValid context raw)
    (h : (Polynomial.normalize context limits index raw).run.run s = (.ok p, s')) :
    TableValid s'.table context.variables ∧ Extends s.table s'.table ∧ s'.support = s.support ∧
      Canonical context s'.table p ∧ denotePoly context s'.table p = denoteRaw context raw := by
  have := Normalize.spec context limits index hraw hT
  rw [h] at this; exact this

/-- A failed `normalize` from a valid table on valid raw input leaves a valid extension of
the table and the support scratch, and reports a `Normalize.Failure`: exhaustion of work, packed bytes or monomials,
or a representation cap (exponent, degree, identifier, address). An exponent failure comes
from a term with a nonzero coefficient and an exponent above `2^32 - 1`. -/
theorem normalize_error {context : Context} {limits : Limits} {index : Nat} {raw : RawPolynomial}
    {s s' : Workspace} {e : ComputeError}
    (hT : TableValid s.table context.variables) (hraw : RawValid context raw)
    (h : (Polynomial.normalize context limits index raw).run.run s = (.error e, s')) :
    TableValid s'.table context.variables ∧ Extends s.table s'.table ∧ s'.support = s.support ∧
      Normalize.Failure e ∧
      (e = .representation .exponent → Normalize.ExponentOverflow raw) := by
  have := Normalize.spec context limits index hraw hT
  rw [h] at this; exact this

/-- info: 'HexGroebnerTheory.Refines.normalize_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms normalize_ok
/-- info: 'HexGroebnerTheory.Refines.normalize_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms normalize_error

end HexGroebnerTheory.Refines
