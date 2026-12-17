/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexSignDet.ThomOrder
public import HexSignDet.MomentCache

public section

namespace Hex.SignDet

variable {E : Type u} {Ctx : Type v} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Sub E] [Mul E] [NatCast E] [DecidableEq Ctx]

/-- Insert a realized full encoding by the largest-differing-index rule.
An impossible rule or duplicate word is an internal error, never a guessed
order. Every comparison checks the common head and full derivative slots. -/
def Thom.insert {sign : E → Int} {context : Ctx}
    (d : Descriptor E Ctx sign context) :
    List (Descriptor E Ctx sign context) → Except BuildError (List (Descriptor E Ctx sign context))
  | [] => .ok [d]
  | e :: es =>
    match d.fullOrder e with
    | some .lt => .ok (d :: e :: es)
    | some .gt => match insert d es with
      | .ok rest => .ok (e :: rest)
      | .error err => .error err
    | _ => .error .system

/-- Inserting into an empty list preserves the supplied descriptor. -/
@[simp] theorem Thom.insert_nil {sign : E → Int} {context : Ctx}
    (d : Descriptor E Ctx sign context) : insert d [] = .ok [d] := by
  simp only [insert]

/-- Insertion succeeds whenever the inserted root strictly compares with
every existing descriptor. This follows the executable insertion branches. -/
theorem Thom.insert_success {sign : E → Int} {context : Ctx}
    (d : Descriptor E Ctx sign context) (ds : List (Descriptor E Ctx sign context))
    (hstrict : ∀ e ∈ ds, d.fullOrder e = some .lt ∨ d.fullOrder e = some .gt) :
    ∃ out, insert d ds = .ok out := by
  induction ds with
  | nil => exact ⟨[d], rfl⟩
  | cons e es ih =>
    rcases hstrict e (by simp) with hlt | hgt
    · exact ⟨d :: e :: es, by simp [insert, hlt]⟩
    · obtain ⟨rest, hr⟩ := ih (fun e he => hstrict e (List.mem_cons_of_mem _ he))
      exact ⟨e :: rest, by simp [insert, hgt, hr]⟩

/-- Successful ordering preserves every descriptor and introduces none. -/
theorem Thom.insert_perm {sign : E → Int} {context : Ctx}
    (d : Descriptor E Ctx sign context) {ds out : List (Descriptor E Ctx sign context)}
    (h : insert d ds = .ok out) : out.Perm (d :: ds) := by
  induction ds generalizing out with
  | nil => simpa [insert] using h.symm
  | cons e es ih =>
    cases hc : d.fullOrder e with
    | none => simp [insert, hc] at h
    | some order =>
      cases order with
      | eq => simp [insert, hc] at h
      | lt =>
        have he : out = d :: e :: es := by simpa [insert, hc] using h.symm
        rw [he]
      | gt =>
        cases hi : insert d es with
        | error err => simp [insert, hc, hi] at h
        | ok rest =>
          have he : out = e :: rest := by simpa [insert, hc, hi] using h.symm
          rw [he]
          exact (List.Perm.cons e (ih hi)).trans (List.Perm.swap _ _ _)

/-- Finite insertion preserves strict sortedness by the proved comparator
laws. The companion's `rootsFrom_ordered` identifies the mathematical order. -/
theorem Thom.insert_sorted {sign : E → Int} {context : Ctx}
    (d : Descriptor E Ctx sign context) {ds out : List (Descriptor E Ctx sign context)}
    (hs : ds.Pairwise (fun a b => a.fullOrder b = some .lt))
    (h : insert d ds = .ok out) : out.Pairwise (fun a b => a.fullOrder b = some .lt) := by
  induction ds generalizing out with
  | nil =>
    have he : out = [d] := by simpa [insert] using h.symm
    simp [he]
  | cons e es ih =>
    obtain ⟨he, hes⟩ := List.pairwise_cons.mp hs
    cases hc : d.fullOrder e with
    | none => simp [insert, hc] at h
    | some order =>
      cases order with
      | eq => simp [insert, hc] at h
      | lt =>
        have hout : out = d :: e :: es := by simpa [insert, hc] using h.symm
        rw [hout]
        apply List.pairwise_cons.mpr
        refine ⟨?_, List.pairwise_cons.mpr ⟨he, hes⟩⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact Descriptor.fullOrder_trans hc (he x hx)
      | gt =>
        cases hi : insert d es with
        | error err => simp [insert, hc, hi] at h
        | ok rest =>
          have hout : out = e :: rest := by simpa [insert, hc, hi] using h.symm
          rw [hout]
          apply List.pairwise_cons.mpr
          refine ⟨?_, ih hes hi⟩
          intro x hx
          have hm := (insert_perm d hi).mem_iff.mp hx
          rcases List.mem_cons.mp hm with rfl | hm
          · exact Descriptor.fullOrder_reverse hc
          · exact he x hm

/-- Extract a full count-one row from a shared checked table. Table invariants
prove the sign shape and lookup; no derivative computation or replay is repeated. -/
def Descriptor.ofFullRow {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    (row : List Int × Nat) (hm : row ∈ (t.table hc).rows.toList) (hone : row.2 = 1) :
    Descriptor E Ctx sign context :=
  ofTable (raw.full row.1) t
    (raw.full_wellFormed row.1 hp
      (((t.table hc).wellFormed row hm).1.trans (raw.full_queries_length []))
      (List.all_eq_true.mpr (fun s hs => decide_eq_true (((t.table hc).wellFormed row hm).2.1 s hs))))
    hctx hc (((t.table hc).count_mem hm).trans hone)

/-- Full-row construction retains the canonical full descriptor and its literal word. -/
theorem Descriptor.ofFullRow_raw {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    (row : List Int × Nat) (hm : row ∈ (t.table hc).rows.toList) (hone : row.2 = 1) :
    (ofFullRow raw t hp hctx hc row hm hone).raw = raw.full row.1 := by
  unfold ofFullRow
  exact ofTable_raw _ _ _ _ _ _

/-- Rechecking a checked full-table row returns the same constructed descriptor. -/
theorem Descriptor.ofReplay_ofFullRow {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    (row : List Int × Nat) (hm : row ∈ (t.table hc).rows.toList) (hone : row.2 = 1) :
    ofReplay? sign context (raw.full row.1) t = some (ofFullRow raw t hp hctx hc row hm hone) := by
  unfold ofFullRow
  exact ofReplay_ofTable _ _ _ _ _ _

/-- Enumerate rows from one checked full table. Only the count-one guard and
Thom insertion run per row; domain/query replay and derivative extraction are shared. -/
def Descriptor.rootsFromTable {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true) :
    (rows : List (List Int × Nat)) →
    (∀ row ∈ rows, row ∈ (t.table hc).rows.toList) →
    Except BuildError (List (Descriptor E Ctx sign context))
  | [], _ => .ok []
  | row :: rows, hrows =>
    if hone : row.2 = 1 then do
      let rest ← rootsFromTable raw t hp hctx hc rows
        (fun row hr => hrows row (List.mem_cons_of_mem _ hr))
      Thom.insert (ofFullRow raw t hp hctx hc row (hrows row (by simp)) hone) rest
    else .error .system

/-- Empty shared-table extraction returns the empty descriptor list. -/
theorem Descriptor.rootsFromTable_nil {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    (hrows : ∀ row ∈ ([] : List (List Int × Nat)), row ∈ (t.table hc).rows.toList) :
    rootsFromTable raw t hp hctx hc [] hrows = .ok [] := by
  simp only [rootsFromTable]

/-- A count-one row follows the actual recursive extraction and insertion. -/
theorem Descriptor.rootsFromTable_cons {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    (row : List Int × Nat) (rows : List (List Int × Nat))
    (hrows : ∀ r ∈ row :: rows, r ∈ (t.table hc).rows.toList) (hone : row.2 = 1) :
    rootsFromTable raw t hp hctx hc (row :: rows) hrows =
      (rootsFromTable raw t hp hctx hc rows
        (fun r hr => hrows r (List.mem_cons_of_mem _ hr))).bind
        (fun rest => Thom.insert
          (ofFullRow raw t hp hctx hc row (hrows row (by simp)) hone) rest) := by
  simp only [rootsFromTable, hone, ↓reduceDIte]
  rfl

/-- Convert a full table to count-one descriptors in Thom order. This helper
checks each raw descriptor against the same complete replay, so an invented
word or a count greater than one cannot become a root descriptor. -/
def Descriptor.rootsFrom (sign : E → Int) (context : Ctx) (raw : RawDescriptor E Ctx)
    (t : Replay E Ctx) : List (List Int × Nat) →
      Except BuildError (List (Descriptor E Ctx sign context))
  | [] => .ok []
  | (signs, count) :: rows =>
    if count ≠ 1 then .error .system
    else match Descriptor.ofReplay? sign context (raw.full signs) t with
      | none => .error .replay
      | some d => match rootsFrom sign context raw t rows with
        | .error err => .error err
        | .ok ds => Thom.insert d ds

/-- Shared extraction is exactly the literal per-descriptor checking path,
including its ordering and diagnostics, on rows of the accepted full table. -/
theorem Descriptor.rootsFromTable_eq {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    (rows : List (List Int × Nat)) (hrows : ∀ row ∈ rows, row ∈ (t.table hc).rows.toList) :
    rootsFromTable raw t hp hctx hc rows hrows = rootsFrom sign context raw t rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨signs, count⟩ := row
    by_cases hone : count = 1
    · subst count
      simp only [rootsFromTable, rootsFrom, ne_eq, not_true_eq_false,
        ↓reduceDIte, ↓reduceIte]
      rw [ofReplay_ofFullRow raw t hp hctx hc (signs, 1) (hrows _ (by simp)) rfl]
      simp only [ih, bind, Except.bind]
      cases rootsFrom sign context raw t rows <;> rfl
    · simp only [rootsFromTable, rootsFrom, hone, ne_eq, not_false_eq_true,
        ↓reduceDIte, ↓reduceIte]

/-- Successful root-list construction keeps exactly the table's encoding
words. It cannot drop a difficult row or add a guessed root while sorting. -/
theorem Descriptor.rootsFrom_perm (sign : E → Int) (context : Ctx)
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx) {rows : List (List Int × Nat)}
    {out : List (Descriptor E Ctx sign context)}
    (h : rootsFrom sign context raw t rows = .ok out) :
    (out.map fun d => d.raw.signs).Perm (rows.map Prod.fst) := by
  induction rows generalizing out with
  | nil =>
    have he : out = [] := by simpa [rootsFrom] using h.symm
    simp [he]
  | cons row rows ih =>
    obtain ⟨signs, count⟩ := row
    by_cases hn : count ≠ 1
    · simp [rootsFrom, hn] at h
    · cases hd : ofReplay? sign context (raw.full signs) t with
      | none => simp [rootsFrom, hn, hd] at h
      | some d =>
        cases hr : rootsFrom sign context raw t rows with
        | error err => simp [rootsFrom, hn, hd, hr] at h
        | ok ds =>
          have hi : Thom.insert d ds = .ok out := by simpa [rootsFrom, hn, hd, hr] using h
          have hs : d.raw.signs = signs := by rw [ofReplay_raw hd]; rfl
          have hp := (Thom.insert_perm d hi).map (fun d => d.raw.signs)
          simp only [List.map_cons, hs] at hp
          exact hp.trans (List.Perm.cons signs (ih hr))

/-- Successful extraction produces exactly one descriptor per supplied row.
This is a finite assembly fact, separate from mathematical root completeness. -/
theorem Descriptor.rootsFrom_length (sign : E → Int) (context : Ctx)
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx) {rows : List (List Int × Nat)}
    {out : List (Descriptor E Ctx sign context)}
    (h : rootsFrom sign context raw t rows = .ok out) : out.length = rows.length := by
  simpa only [List.length_map] using (rootsFrom_perm sign context raw t h).length_eq

/-- Every row accepted by extraction has count one. These table counts are
occurrences of full sign words, not polynomial root multiplicities. -/
theorem Descriptor.rootsFrom_counts (sign : E → Int) (context : Ctx)
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx) {rows : List (List Int × Nat)}
    {out : List (Descriptor E Ctx sign context)}
    (h : rootsFrom sign context raw t rows = .ok out) :
    ∀ row ∈ rows, row.2 = 1 := by
  induction rows generalizing out with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨signs, count⟩ := row
    by_cases hn : count ≠ 1
    · simp [rootsFrom, hn] at h
    · cases hd : ofReplay? sign context (raw.full signs) t with
      | none => simp [rootsFrom, hn, hd] at h
      | some d =>
        cases hr : rootsFrom sign context raw t rows with
        | error err => simp [rootsFrom, hn, hd, hr] at h
        | ok ds =>
          intro row hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact Classical.byContradiction hn
          · exact ih hr row hm

/-- Every extracted descriptor retains the caller's literal domain and the
canonical full derivative slots. Sorting changes only its list position. -/
theorem Descriptor.rootsFrom_raw (sign : E → Int) (context : Ctx)
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx) {rows : List (List Int × Nat)}
    {out : List (Descriptor E Ctx sign context)}
    (h : rootsFrom sign context raw t rows = .ok out) :
    ∀ d ∈ out, ∃ signs, d.raw = raw.full signs := by
  induction rows generalizing out with
  | nil =>
    have he : out = [] := by simpa [rootsFrom] using h.symm
    simp [he]
  | cons row rows ih =>
    obtain ⟨signs, count⟩ := row
    by_cases hn : count ≠ 1
    · simp [rootsFrom, hn] at h
    · cases hd : ofReplay? sign context (raw.full signs) t with
      | none => simp [rootsFrom, hn, hd] at h
      | some d =>
        cases hr : rootsFrom sign context raw t rows with
        | error err => simp [rootsFrom, hn, hd, hr] at h
        | ok ds =>
          have hi : Thom.insert d ds = .ok out := by simpa [rootsFrom, hn, hd, hr] using h
          intro e he
          have he := (Thom.insert_perm d hi).mem_iff.mp he
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨signs, ofReplay_raw hd⟩
          · exact ih hr e he

/-- Successful enumeration is strictly sorted by the actual finite comparator.
The companion identifies this order with the mathematical root order. -/
theorem Descriptor.rootsFrom_sorted (sign : E → Int) (context : Ctx)
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx) {rows : List (List Int × Nat)}
    {out : List (Descriptor E Ctx sign context)}
    (h : rootsFrom sign context raw t rows = .ok out) :
    out.Pairwise (fun a b => a.fullOrder b = some .lt) := by
  induction rows generalizing out with
  | nil =>
    have he : out = [] := by simpa [rootsFrom] using h.symm
    simp [he]
  | cons row rows ih =>
    obtain ⟨signs, count⟩ := row
    by_cases hn : count ≠ 1
    · simp [rootsFrom, hn] at h
    · cases hd : ofReplay? sign context (raw.full signs) t with
      | none => simp [rootsFrom, hn, hd] at h
      | some d =>
        cases hr : rootsFrom sign context raw t rows with
        | error err => simp [rootsFrom, hn, hd, hr] at h
        | ok ds =>
          have hi : Thom.insert d ds = .ok out := by simpa [rootsFrom, hn, hd, hr] using h
          exact Thom.insert_sorted d (ih hr) hi

/-- Shared extraction preserves every input row, by its exact correspondence
with the literal per-descriptor checking path. -/
theorem Descriptor.rootsFromTable_perm {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    {rows : List (List Int × Nat)} (hrows : ∀ row ∈ rows, row ∈ (t.table hc).rows.toList)
    {out : List (Descriptor E Ctx sign context)}
    (h : rootsFromTable raw t hp hctx hc rows hrows = .ok out) :
    (out.map fun d => d.raw.signs).Perm (rows.map Prod.fst) :=
  rootsFrom_perm sign context raw t ((rootsFromTable_eq raw t hp hctx hc rows hrows).symm.trans h)

/-- Shared extraction retains the finite strict sortedness guarantee. -/
theorem Descriptor.rootsFromTable_sorted {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    {rows : List (List Int × Nat)} (hrows : ∀ row ∈ rows, row ∈ (t.table hc).rows.toList)
    {out : List (Descriptor E Ctx sign context)}
    (h : rootsFromTable raw t hp hctx hc rows hrows = .ok out) :
    out.Pairwise (fun a b => a.fullOrder b = some .lt) :=
  rootsFrom_sorted sign context raw t
    ((rootsFromTable_eq raw t hp hctx hc rows hrows).symm.trans h)

variable [Neg E] [Inv E]

/-- Enumerate all full encodings and order them by Thom's rule. Only invalid
root domains return `none`; arbitrary coefficient operations retain internal
diagnostics. The companion proves actual success under lawful interpretations.
Constants admit no well-formed full encoding; their branch retains the literal
per-descriptor checking path. -/
def Descriptor.buildRoots (sign : E → Int) (context : Ctx) (p : DensePoly E)
    (a b : Endpoint E) : Except BuildError (Option (List (Descriptor E Ctx sign context))) :=
  match hd : Sturm.prepare sign p a b with
  | none => .ok none
  | some domain =>
    let raw : RawDescriptor E Ctx := ⟨context, p, a, b, [], []⟩
    match buildPrepared context domain (raw.full []).queries with
    | .error err => .error err
    | .ok t =>
      have bindings := Sturm.prepare_eq_some sign p a b domain hd
      have hc : t.val.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true := by
        simpa only [bindings.1, bindings.2.1, bindings.2.2.1, bindings.2.2.2] using t.property
      let table := t.val.table hc
      let result := if hp : 0 < p.natDegree then
        rootsFromTable raw t.val hp rfl hc table.rows.toList (fun _ hm => hm)
        else rootsFrom sign context raw t.val table.rows.toList
      match result with
      | .error err => .error err
      | .ok roots => .ok (some roots)

/-- Only failed preparation returns the public absent-domain result;
internal errors and successful extraction cannot become `none`. -/
theorem Descriptor.buildRoots_none {sign : E → Int} {context : Ctx}
    (p : DensePoly E) (a b : Endpoint E) :
    buildRoots sign context p a b = .ok none ↔ Sturm.prepare sign p a b = none := by
  unfold buildRoots
  split
  · rename_i hn
    exact ⟨fun _ => hn, fun _ => rfl⟩
  · rename_i domain hd
    have hp : Sturm.prepare sign p a b ≠ none := by simp [hd]
    refine ⟨?_, fun hn => False.elim (hp hn)⟩
    intro h
    dsimp only at h
    split at h
    · cases h
    · split at h <;> cases h

/-- `buildRoots` on new endpoints for an already prepared head. Retargeting
`domain` replaces preparation, and moment data is taken from and added to
`cache`. The result is `buildRoots` (`buildRootsWith_eq`). -/
def Descriptor.buildRootsWith {sign : E → Int} {p : DensePoly E}
    (cache : MomentCache sign p true) (context : Ctx) (domain : Sturm.PreparedDomain E)
    (hd : domain.sign = sign ∧ domain.head = p) (a b : Endpoint E) :
    Except BuildError (Option (List (Descriptor E Ctx sign context))) ×
      MomentCache sign p true :=
  match hw : domain.withEndpoints? a b with
  | none => (.ok none, cache)
  | some cell =>
    have bindings := Sturm.PreparedDomain.withEndpoints_bindings domain cell a b hw
    let raw : RawDescriptor E Ctx := ⟨context, p, a, b, [], []⟩
    match buildPreparedWith cache context cell ⟨bindings.1.trans hd.1, bindings.2.1.trans hd.2⟩
        (raw.full []).queries with
    | (.error err, cache) => (.error err, cache)
    | (.ok t, cache) =>
      have hc : t.val.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true := by
        simpa only [bindings.1, hd.1, bindings.2.1, hd.2, bindings.2.2.2.1, bindings.2.2.2.2]
          using t.property
      let table := t.val.table hc
      let result := if hp : 0 < p.natDegree then
        rootsFromTable raw t.val hp rfl hc table.rows.toList (fun _ hm => hm)
        else rootsFrom sign context raw t.val table.rows.toList
      match result with
      | .error err => (.error err, cache)
      | .ok roots => (.ok (some roots), cache)

/-- Retargeting and the cache leave the enumeration unchanged. -/
theorem Descriptor.buildRootsWith_eq {sign : E → Int} {p : DensePoly E}
    (cache : MomentCache sign p true) (context : Ctx) (domain : Sturm.PreparedDomain E)
    (hd : domain.sign = sign ∧ domain.head = p) (a b : Endpoint E) :
    (buildRootsWith cache context domain hd a b).1 = buildRoots sign context p a b := by
  have hw := Sturm.PreparedDomain.withEndpoints_eq domain a b
  rw [hd.1, hd.2] at hw
  unfold buildRoots
  split
  · rename_i hn
    rw [hn] at hw
    unfold buildRootsWith
    split
    · rfl
    · rename_i d hdom
      rw [hdom] at hw
      cases hw
  · rename_i cell hcell
    rw [hcell] at hw
    unfold buildRootsWith
    split
    · rename_i hn
      rw [hn] at hw
      cases hw
    · rename_i d hdom
      rw [hdom] at hw
      cases hw
      dsimp only
      have he := buildPreparedWith_eq cache context cell
        ⟨(Sturm.PreparedDomain.withEndpoints_bindings domain cell a b hdom).1.trans hd.1,
          (Sturm.PreparedDomain.withEndpoints_bindings domain cell a b hdom).2.1.trans hd.2⟩
        ((⟨context, p, a, b, [], []⟩ : RawDescriptor E Ctx).full []).queries
      revert he
      generalize buildPreparedWith cache context cell _ _ = r
      obtain ⟨r, c⟩ := r
      intro he
      dsimp only at he
      subst he
      cases buildPrepared context cell ((⟨context, p, a, b, [], []⟩ : RawDescriptor E Ctx).full []).queries with
      | error err => rfl
      | ok t =>
        dsimp only
        by_cases hp : 0 < p.natDegree
        · simp only [hp, ↓reduceDIte]
          split <;> rename_i heq <;> rw [heq]
        · simp only [hp, ↓reduceDIte]
          split <;> rename_i heq <;> rw [heq]

/-- Compiled form of `buildRoots`: prepare once, then enumerate with an empty
moment cache, so every node shares one replay of the domain and each moment's
chain is replayed once. -/
def Descriptor.buildRootsImpl (sign : E → Int) (context : Ctx) (p : DensePoly E)
    (a b : Endpoint E) : Except BuildError (Option (List (Descriptor E Ctx sign context))) :=
  match hd : Sturm.prepare sign p a b with
  | none => .ok none
  | some domain =>
    have bindings := Sturm.prepare_eq_some sign p a b domain hd
    (buildRootsWith [] context domain ⟨bindings.1, bindings.2.1⟩ a b).1

/-- Compiled code runs `buildRootsImpl` for `buildRoots`. -/
@[csimp] theorem Descriptor.buildRoots_eq_impl : @buildRoots = @buildRootsImpl := by
  funext E Ctx _ _ _ _ _ _ _ _ _ _ sign context p a b
  unfold buildRootsImpl
  split
  · rename_i hn
    exact (buildRoots_none p a b).mpr hn
  · rw [buildRootsWith_eq]

/-- A successful extraction from the actual prepared full table is returned
by the public producer. This exposes its assembly without another algorithm. -/
theorem Descriptor.buildRoots_ofTable {sign : E → Int} {context : Ctx}
    (p : DensePoly E) (a b : Endpoint E) (domain : Sturm.PreparedDomain E)
    (hd : Sturm.prepare sign p a b = some domain)
    (t : {t : Replay E Ctx // t.check domain.sign context domain.head
      domain.lower domain.upper
        ((⟨context, p, a, b, [], []⟩ : RawDescriptor E Ctx).full []).queries = true})
    (ht : buildPrepared context domain
      ((⟨context, p, a, b, [], []⟩ : RawDescriptor E Ctx).full []).queries = .ok t)
    (hp : 0 < p.natDegree) (out : List (Descriptor E Ctx sign context))
    (hr : rootsFrom sign context ⟨context, p, a, b, [], []⟩ t.val
      t.val.node.system.tableRows.toList = .ok out) :
    buildRoots sign context p a b = .ok (some out) := by
  unfold buildRoots
  split
  · rename_i hn
    simp only [hd, reduceCtorEq] at hn
  · rename_i other hother
    have he : other = domain := Option.some.inj (hother.symm.trans hd)
    subst other
    simp only [ht, hp, ↓reduceDIte, rootsFromTable_eq, Replay.table_rows, hr]

/-- An actual empty full table makes enumeration succeed with no descriptors,
in both degree branches. No ordering or count-one guard is needed. -/
theorem Descriptor.buildRoots_ofEmpty {sign : E → Int} {context : Ctx}
    (p : DensePoly E) (a b : Endpoint E) (domain : Sturm.PreparedDomain E)
    (hd : Sturm.prepare sign p a b = some domain)
    (t : {t : Replay E Ctx // t.check domain.sign context domain.head
      domain.lower domain.upper
        ((⟨context, p, a, b, [], []⟩ : RawDescriptor E Ctx).full []).queries = true})
    (ht : buildPrepared context domain
      ((⟨context, p, a, b, [], []⟩ : RawDescriptor E Ctx).full []).queries = .ok t)
    (hr : t.val.node.system.tableRows.toList = []) :
    buildRoots sign context p a b = .ok (some []) := by
  unfold buildRoots
  split
  · rename_i hn
    simp only [hd, reduceCtorEq] at hn
  · rename_i other hother
    have he : other = domain := Option.some.inj (hother.symm.trans hd)
    subst other
    by_cases hp : 0 < p.natDegree
    · simp only [ht, Replay.table_rows, hr, hp, ↓reduceDIte, rootsFromTable]
    · simp only [ht, Replay.table_rows, hr, hp, ↓reduceDIte, rootsFrom]

/-- A full table with one unit-count row makes enumeration succeed. Inserting
into the empty list requires no Thom ordering theorem. -/
theorem Descriptor.buildRoots_ofSingle {sign : E → Int} {context : Ctx}
    (p : DensePoly E) (a b : Endpoint E) (domain : Sturm.PreparedDomain E)
    (hd : Sturm.prepare sign p a b = some domain)
    (t : {t : Replay E Ctx // t.check domain.sign context domain.head
      domain.lower domain.upper
        ((⟨context, p, a, b, [], []⟩ : RawDescriptor E Ctx).full []).queries = true})
    (ht : buildPrepared context domain
      ((⟨context, p, a, b, [], []⟩ : RawDescriptor E Ctx).full []).queries = .ok t)
    (row : List Int × Nat) (hr : t.val.node.system.tableRows.toList = [row])
    (hone : row.2 = 1) (hp : 0 < p.natDegree) :
    ∃ out, buildRoots sign context p a b = .ok (some out) := by
  unfold buildRoots
  split
  · rename_i hn
    simp only [hd, reduceCtorEq] at hn
  · rename_i other hother
    have he : other = domain := Option.some.inj (hother.symm.trans hd)
    subst other
    simp [ht, Replay.table_rows, hr, hp, rootsFromTable, hone, bind, Except.bind, Thom.insert]

/-- Successful public root construction extracts from its actual prepared
BKR table. Both degree branches agree with literal per-descriptor replay. -/
theorem Descriptor.buildRoots_spec {sign : E → Int} {context : Ctx} {p : DensePoly E}
    {a b : Endpoint E} {out : List (Descriptor E Ctx sign context)}
    (h : buildRoots sign context p a b = .ok (some out)) :
    let raw : RawDescriptor E Ctx := ⟨context, p, a, b, [], []⟩
    ∃ domain, Sturm.prepare sign p a b = some domain ∧
      ∃ t, buildPrepared context domain (raw.full []).queries = .ok t ∧
        rootsFrom sign context raw t.val t.val.node.system.tableRows.toList = .ok out := by
  dsimp only
  unfold buildRoots at h
  split at h
  · cases h
  · rename_i domain hd
    dsimp only at h
    split at h
    · contradiction
    · rename_i t ht
      refine ⟨domain, hd, t, ht, ?_⟩
      simp only [rootsFromTable_eq, dite_eq_ite, ite_self, Replay.table_rows] at h
      split at h
      · contradiction
      · cases h
        assumption

/-- Every public result retains the requested context, polynomial, interval
and canonical full derivative indices, including singleton output lists. -/
theorem Descriptor.buildRoots_raw {sign : E → Int} {context : Ctx} {p : DensePoly E}
    {a b : Endpoint E} {out : List (Descriptor E Ctx sign context)}
    (h : buildRoots sign context p a b = .ok (some out)) :
    ∀ d ∈ out, ∃ signs,
      d.raw = ({context, head := p, lower := a, upper := b, indices := [], signs := []} :
        RawDescriptor E Ctx).full signs := by
  obtain ⟨_, _, t, _, hs⟩ := buildRoots_spec h
  exact rootsFrom_raw sign context _ t.val hs

/-- Successful enumeration of a constant head must be empty: every returned
full descriptor has a well-formed positive-degree head. This uses only shape. -/
theorem Descriptor.buildRoots_constant {sign : E → Int} {context : Ctx} {p : DensePoly E}
    {a b : Endpoint E} {out : List (Descriptor E Ctx sign context)}
    (hp : p.natDegree = 0) (h : buildRoots sign context p a b = .ok (some out)) : out = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d hd
  obtain ⟨signs, he⟩ := buildRoots_raw h d hd
  have hw := (RawDescriptor.check_eq d.accepted).1
  simp [he, RawDescriptor.wellFormed, RawDescriptor.full, hp] at hw

/-- The public entry point preserves all full sign words of the actual
produced table, including when the constant branch returns an empty list. -/
theorem Descriptor.buildRoots_perm {sign : E → Int} {context : Ctx} {p : DensePoly E}
    {a b : Endpoint E} {out : List (Descriptor E Ctx sign context)}
    (h : buildRoots sign context p a b = .ok (some out)) :
    let raw : RawDescriptor E Ctx := ⟨context, p, a, b, [], []⟩
    ∃ domain, Sturm.prepare sign p a b = some domain ∧
      ∃ t, buildPrepared context domain (raw.full []).queries = .ok t ∧
        (out.map fun d => d.raw.signs).Perm (t.val.node.system.tableRows.toList.map Prod.fst) := by
  obtain ⟨domain, hd, t, ht, hs⟩ := buildRoots_spec h
  exact ⟨domain, hd, t, ht, rootsFrom_perm sign context _ _ hs⟩

/-- The public entry point is strictly sorted by its actual finite comparator,
without caller-supplied order laws. The companion's `buildRoots_ordered`
identifies this order with the mathematical root order. -/
theorem Descriptor.buildRoots_sorted {sign : E → Int} {context : Ctx}
    {p : DensePoly E} {a b : Endpoint E} {out : List (Descriptor E Ctx sign context)}
    (h : buildRoots sign context p a b = .ok (some out)) :
    out.Pairwise (fun a b => a.fullOrder b = some .lt) := by
  obtain ⟨_, _, t, _, hs⟩ := buildRoots_spec h
  exact rootsFrom_sorted sign context _ t.val hs

end Hex.SignDet
