/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealFormula
public import HexRealCoefficients.IsolationCheck

public section

/-! Finite literal root-sign queries for the atoms of one source formula. -/

namespace Hex.RCF.RealCoefficients.FieldRootSigns

open Hex Hex.RealFormula

/-- One row of a root-sign table, keyed by a formula atom's polynomial, with one sign
certificate per isolated root. -/
structure Entry (E : Type u) (Ctx : Type v) (n roots : Nat)
    [Zero E] [DecidableEq E] where
  /-- The polynomial compared with zero in the formula atom. -/
  atom : RealFormula.Poly n
  /-- A certificate for the sign of that polynomial at each isolated root. -/
  evidence : Vector (TarskiCertificate E E Ctx) roots

/-- Root-sign rows for the atoms of one formula. -/
structure Table (E : Type u) (Ctx : Type v) (n roots : Nat)
    [Zero E] [DecidableEq E] where
  /-- The rows of the table. -/
  entries : List (Entry E Ctx n roots)

namespace Table

variable {E : Type u} {Ctx : Type v} {n roots : Nat}
variable [Zero E] [DecidableEq E] [One E] [Add E] [Sub E] [Mul E]
variable [NatCast E] [DecidableEq Ctx]

/-- Whether `row.atom` equals the supplied polynomial. -/
@[expose] def sameAtom (atom : RealFormula.Poly n) (row : Entry E Ctx n roots) : Bool :=
  if row.atom = atom then true else false

/-- An unlisted atom receives the caller's fallback certificate. The checker
rejects this case for every atom used in the formula. -/
@[expose] def evidence (table : Table E Ctx n roots)
    (fallback : TarskiCertificate E E Ctx) (i : Fin roots)
    (atom : RealFormula.Poly n) : TarskiCertificate E E Ctx :=
  ((table.entries.find? (sameAtom atom)).map
    (fun row => row.evidence[i])).getD fallback

/-- The sign recorded for `atom` at root `i`, from `evidence` with the given fallback. -/
@[expose] def value (table : Table E Ctx n roots)
    (fallback : TarskiCertificate E E Ctx) (i : Fin roots)
    (atom : RealFormula.Poly n) : Int :=
  (table.evidence fallback i atom).value

/-- Traverse the actual formula atoms and every root. Missing rows reject
before the supplied query validator is called. -/
@[expose] def checkWith (table : Table E Ctx n roots) (formula : QF n)
    (accept : RealFormula.Poly n → Fin roots → TarskiCertificate E E Ctx → Bool) : Bool :=
  formula.polys.all fun atom =>
    match table.entries.find? (sameAtom atom) with
    | none => false
    | some row => (List.finRange roots).all fun i => accept atom i row.evidence[i]

omit [One E] [Add E] [Sub E] [Mul E] [NatCast E] [DecidableEq Ctx] in
/-- Acceptance supplies a checked query for each actual atom at each root.
The fallback cannot be used to accept an absent row. -/
theorem query_checkedWith (table : Table E Ctx n roots) (formula : QF n)
    (accept : RealFormula.Poly n → Fin roots → TarskiCertificate E E Ctx → Bool)
    (h : table.checkWith formula accept = true)
    (i : Fin roots) (atom : RealFormula.Poly n) (ha : atom ∈ formula.polys)
    (fallback : TarskiCertificate E E Ctx) :
    accept atom i (table.evidence fallback i atom) = true := by
  have hrow := List.all_eq_true.mp h atom ha
  cases hfind : table.entries.find? (sameAtom atom) with
  | none => simp [hfind] at hrow
  | some row =>
      simp only [hfind] at hrow
      have hi := List.all_eq_true.mp hrow i (List.mem_finRange i)
      simpa only [evidence, hfind, Option.map_some, Option.getD_some] using hi

/-- Bind the complete ordered row inventory and validate every retained row,
including repeated atoms. Unused or corrupt duplicate rows cannot hide behind
a previous matching row. -/
@[expose] def checkRows {E : Type u} {Ctx : Type v} {n roots : Nat}
    [Zero E] [DecidableEq E] (table : Table E Ctx n roots) (formula : QF n)
    (accept : RealFormula.Poly n → Fin roots → TarskiCertificate E E Ctx → Bool) : Bool :=
  Decidable.decide (table.entries.map (fun row => row.atom) = formula.polys) &&
    table.entries.all fun row => (List.finRange roots).all fun i => accept row.atom i row.evidence[i]

/-- Complete checked rows supply the existing source-atom lookup interface. -/
theorem checkRows_checked {E : Type u} {Ctx : Type v} {n roots : Nat}
    [Zero E] [DecidableEq E] (table : Table E Ctx n roots) (formula : QF n)
    (accept : RealFormula.Poly n → Fin roots → TarskiCertificate E E Ctx → Bool)
    (accepted : table.checkRows formula accept = true) : table.checkWith formula accept = true := by
  simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at accepted
  unfold checkWith
  apply List.all_eq_true.mpr
  intro atom member
  cases found : table.entries.find? (sameAtom atom) with
  | none =>
      have listed : atom ∈ table.entries.map (fun row => row.atom) := by
        rw [accepted.1]
        exact member
      obtain ⟨row, rowMember, equality⟩ := List.mem_map.mp listed
      have absent := List.find?_eq_none.mp found row rowMember
      simp [sameAtom, equality] at absent
  | some row =>
      have matched : row.atom = atom := by
        simpa [sameAtom] using List.find?_some found
      simpa only [matched] using
        List.all_eq_true.mp accepted.2 row (List.mem_of_find?_eq_some found)

/-- Check every actual atom on every isolated root against its own original
polynomial and exact dyadic interval. Missing rows fail closed. -/
@[expose] def check (table : Table E Ctx n roots) (sign : E → Int)
    (point : Dyadic → E) (context : Ctx) (head : DensePoly E)
    (intervals : Vector DyadicInterval roots)
    (query : RealFormula.Poly n → DensePoly E) (formula : QF n) : Bool :=
  table.checkWith formula fun atom i cert =>
    let interval := intervals[i]
    Sturm.check sign context head (query atom)
      (.finite (point interval.lower)) (.finite (point interval.upper)) cert.value cert

/-- A successful full check supplies the exact query required for any source
atom at any root; copied rows still fail the shared binding checker. -/
theorem query_checked (table : Table E Ctx n roots) (sign : E → Int)
    (point : Dyadic → E) (context : Ctx) (head : DensePoly E)
    (intervals : Vector DyadicInterval roots)
    (query : RealFormula.Poly n → DensePoly E) (formula : QF n)
    (h : table.check sign point context head intervals query formula = true)
    (i : Fin roots) (atom : RealFormula.Poly n) (ha : atom ∈ formula.polys)
    (fallback : TarskiCertificate E E Ctx) :
    Sturm.check sign context head (query atom)
      (.finite (point intervals[i].lower)) (.finite (point intervals[i].upper))
      (table.value fallback i atom) (table.evidence fallback i atom) = true :=
  table.query_checkedWith formula _ h i atom ha fallback

/-- Produce every atom row from supplied remainder chains, the `i`-th for the `i`-th
atom of `formula.polys`, each shared across the atom's root intervals; chains past the
last atom are ignored. No coefficient inverse or field instance is needed. The
retained rows are checked as in replay, which requires a row for every atom in order,
so the result is `none` unless every atom has a chain that checks as its query. -/
@[expose] def buildFrom (sign : E → Int) (point : Dyadic → E)
    (context : Ctx) (head : DensePoly E)
    (cert : IsolationReplay E Ctx) (query : RealFormula.Poly n → DensePoly E)
    (formula : QF n) (remainders : List (SignedRemainderChain E)) :
    Option (Table E Ctx n cert.isolations.intervals.size) :=
  let entries := (formula.polys.zip remainders).map fun (atom, remainders) =>
    let q := query atom
    (⟨atom, Vector.ofFn fun i =>
      let interval := cert.isolations.intervals[i]
      TarskiCertificate.fromChains sign (EndpointSigns.ofSign sign) context head q
        (.finite (point interval.lower)) (.finite (point interval.upper))
        cert.total.squarefree remainders⟩ : Entry E Ctx n cert.isolations.intervals.size)
  let table : Table E Ctx n cert.isolations.intervals.size := ⟨entries⟩
  if table.checkRows formula (fun atom i evidence =>
      let interval := cert.isolations.intervals[i]
      Sturm.check sign context head (query atom)
        (.finite (point interval.lower)) (.finite (point interval.upper)) evidence.value evidence) then
    some table
  else none

/-- Produce every atom row using an explicit signed-remainder normalizer: `buildFrom`
with each atom's producer chain. -/
@[expose] def buildWith [Neg E] (sign : E → Int) (point : Dyadic → E)
    (normalize : DensePoly E → E × DensePoly E)
    (context : Ctx) (head : DensePoly E)
    (cert : IsolationReplay E Ctx) (query : RealFormula.Poly n → DensePoly E)
    (formula : QF n) : Option (Table E Ctx n cert.isolations.intervals.size) :=
  buildFrom sign point context head cert query formula
    (formula.polys.map fun atom => SignedRemainderChain.build sign normalize head (query atom))

/-- Pairing a list with an image of itself is the image of the paired map. -/
private theorem zip_map_self {α : Type u'} {β : Type v'} {γ : Type w'} (l : List α) (g : α → β)
    (f : α × β → γ) : (l.zip (l.map g)).map f = l.map fun a => f (a, g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/-- The rows `buildFrom` assembles from one chain per atom, in formula order with
duplicates retained. -/
@[expose] def rowsFrom (sign : E → Int) (point : Dyadic → E) (context : Ctx)
    (head : DensePoly E) (cert : IsolationReplay E Ctx)
    (query : RealFormula.Poly n → DensePoly E) (formula : QF n)
    (chains : RealFormula.Poly n → SignedRemainderChain E) :
    Table E Ctx n cert.isolations.intervals.size :=
  ⟨formula.polys.map fun atom =>
    ⟨atom, Vector.ofFn fun i =>
      let interval := cert.isolations.intervals[i]
      TarskiCertificate.fromChains sign (EndpointSigns.ofSign sign) context head (query atom)
        (.finite (point interval.lower)) (.finite (point interval.upper))
        cert.total.squarefree (chains atom)⟩⟩

/-- On one chain per atom, `buildFrom` returns `rowsFrom` exactly when its rows pass
the replay row check. -/
theorem buildFrom_map (sign : E → Int) (point : Dyadic → E) (context : Ctx)
    (head : DensePoly E) (cert : IsolationReplay E Ctx)
    (query : RealFormula.Poly n → DensePoly E) (formula : QF n)
    (chains : RealFormula.Poly n → SignedRemainderChain E) :
    buildFrom sign point context head cert query formula (formula.polys.map chains) =
      let table := rowsFrom sign point context head cert query formula chains
      if table.checkRows formula (fun atom i evidence =>
          let interval := cert.isolations.intervals[i]
          Sturm.check sign context head (query atom)
            (.finite (point interval.lower)) (.finite (point interval.upper))
            evidence.value evidence) then
        some table
      else none := by
  simp only [buildFrom, rowsFrom, zip_map_self]
  rfl

/-- A chain that is never read: over an isolation with no roots every row's evidence
vector is empty. -/
@[expose] def unusedChain : SignedRemainderChain E := ⟨#[], #[], ⟨0, 0, 0⟩, #[], none⟩

omit [One E] [NatCast E] [DecidableEq Ctx] in
/-- Over an isolation with no roots, rows do not depend on their queries or chains. -/
theorem rowsFrom_empty (sign : E → Int) (point : Dyadic → E) (context : Ctx)
    (head : DensePoly E) (cert : IsolationReplay E Ctx) (formula : QF n)
    (empty : cert.isolations.intervals.size = 0)
    (query query' : RealFormula.Poly n → DensePoly E)
    (chains chains' : RealFormula.Poly n → SignedRemainderChain E) :
    rowsFrom sign point context head cert query formula chains =
      rowsFrom sign point context head cert query' formula chains' := by
  simp only [rowsFrom, Table.mk.injEq]
  apply List.map_congr_left
  intro atom _
  simp only [Entry.mk.injEq, true_and]
  ext i hi
  exact absurd empty (by omega)

omit [One E] [NatCast E] [DecidableEq Ctx] in
/-- Over an isolation with no roots, every row check passes vacuously. -/
theorem checkRows_empty (sign : E → Int) (point : Dyadic → E) (context : Ctx)
    (head : DensePoly E) (cert : IsolationReplay E Ctx) (formula : QF n)
    (empty : cert.isolations.intervals.size = 0)
    (query : RealFormula.Poly n → DensePoly E)
    (chains : RealFormula.Poly n → SignedRemainderChain E)
    (accept : RealFormula.Poly n → Fin cert.isolations.intervals.size →
      TarskiCertificate E E Ctx → Bool) :
    (rowsFrom sign point context head cert query formula chains).checkRows formula accept =
      true := by
  simp only [checkRows, rowsFrom, List.map_map, Function.comp_def, List.map_id', decide_true,
    Bool.true_and]
  apply List.all_eq_true.mpr
  intro row _
  apply List.all_eq_true.mpr
  intro i _
  exact absurd empty (by have := i.isLt; omega)

/-- Produce one literal query per formula atom and root cell with `buildFrom`: each
atom's query and its remainder chain under the field Sturm normalizer are computed
once and shared across its root intervals, and not computed at all when there are
no roots. Successful construction returns only a table accepted by the same checker
used in replay. -/
@[expose] def build [Neg E] [Inv E] (sign : E → Int) (point : Dyadic → E)
    (context : Ctx) (head : DensePoly E)
    (cert : IsolationReplay E Ctx) (query : RealFormula.Poly n → DensePoly E)
    (formula : QF n) :
    Option (Table E Ctx n cert.isolations.intervals.size) :=
  buildFrom sign point context head cert
    (fun atom => if cert.isolations.intervals.size = 0 then 0 else query atom) formula
    (formula.polys.map fun atom =>
      if cert.isolations.intervals.size = 0 then unusedChain
      else SignedRemainderChain.build sign (Sturm.normalize sign) head (query atom))

/-- `build` returns the rows of the producer chains exactly when they pass the replay
row check; the no-root guards do not change the result. -/
theorem build_eq [Neg E] [Inv E] (sign : E → Int) (point : Dyadic → E)
    (context : Ctx) (head : DensePoly E)
    (cert : IsolationReplay E Ctx) (query : RealFormula.Poly n → DensePoly E)
    (formula : QF n) :
    build sign point context head cert query formula =
      buildFrom sign point context head cert query formula (formula.polys.map fun atom =>
        SignedRemainderChain.build sign (Sturm.normalize sign) head (query atom)) := by
  by_cases empty : cert.isolations.intervals.size = 0
  · rw [build, buildFrom_map, buildFrom_map]
    simp only [checkRows_empty sign point context head cert formula empty, ↓reduceIte]
    exact congrArg some (rowsFrom_empty sign point context head cert formula empty _ _ _ _)
  · simp only [build, empty, ↓reduceIte]

/-- A successful `build` returns the rows of the producer chains, whose entries are
the per-root queries `IsolationReplay.queryAt`. -/
theorem build_eq_rows [Neg E] [Inv E] (sign : E → Int) (point : Dyadic → E)
    (context : Ctx) (head : DensePoly E)
    (cert : IsolationReplay E Ctx) (query : RealFormula.Poly n → DensePoly E)
    (formula : QF n) (table : Table E Ctx n cert.isolations.intervals.size)
    (h : build sign point context head cert query formula = some table) :
    table = rowsFrom sign point context head cert query formula
        (fun atom => SignedRemainderChain.build sign (Sturm.normalize sign) head (query atom)) ∧
      table.checkRows formula (fun atom i evidence =>
        let interval := cert.isolations.intervals[i]
        Sturm.check sign context head (query atom)
          (.finite (point interval.lower)) (.finite (point interval.upper))
          evidence.value evidence) = true := by
  rw [build_eq, buildFrom_map] at h
  dsimp only at h
  split at h
  · next hc =>
      cases Option.some.inj h
      exact ⟨rfl, hc⟩
  · simp at h

/-- A table returned by `build` passes `Table.check`. -/
theorem build_checked [Neg E] [Inv E] (sign : E → Int) (point : Dyadic → E)
    (context : Ctx) (head : DensePoly E)
    (cert : IsolationReplay E Ctx) (query : RealFormula.Poly n → DensePoly E)
    (formula : QF n) (table : Table E Ctx n cert.isolations.intervals.size)
    (h : build sign point context head cert query formula = some table) :
    table.check sign point context head cert.isolations.intervals.toVector query formula = true :=
  checkRows_checked table formula _ (build_eq_rows sign point context head cert query formula
    table h).2

end Table

end Hex.RCF.RealCoefficients.FieldRootSigns
