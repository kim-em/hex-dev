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

/-- Strict comparability of two descriptors under the finite Thom comparator. -/
abbrev Thom.Comparable {sign : E → Int} {context : Ctx}
    (a b : Descriptor E Ctx sign context) : Prop :=
  a.fullOrder b = some .lt ∨ a.fullOrder b = some .gt

/-- Merge two lists by the largest-differing-index rule. An impossible rule or
duplicate word between the compared heads is an internal error, never a
guessed order. -/
def Thom.merge {sign : E → Int} {context : Ctx} :
    List (Descriptor E Ctx sign context) → List (Descriptor E Ctx sign context) →
      Except BuildError (List (Descriptor E Ctx sign context))
  | [], ys => .ok ys
  | x :: xs, [] => .ok (x :: xs)
  | x :: xs, y :: ys =>
    match x.fullOrder y with
    | some .lt => match merge xs (y :: ys) with
      | .ok rest => .ok (x :: rest)
      | .error err => .error err
    | some .gt => match merge (x :: xs) ys with
      | .ok rest => .ok (y :: rest)
      | .error err => .error err
    | _ => .error .system
termination_by xs ys => xs.length + ys.length

/-- Sort realized full encodings by the largest-differing-index rule with a
top-down merge sort. Every comparison it makes checks the common head and full
derivative slots; an impossible rule or duplicate word is an internal error.
Every pair adjacent in the final order is compared, so a duplicate word is
always detected. -/
def Thom.sort {sign : E → Int} {context : Ctx}
    (ds : List (Descriptor E Ctx sign context)) :
    Except BuildError (List (Descriptor E Ctx sign context)) :=
  if ds.length < 2 then .ok ds
  else do
    let left ← sort (ds.take (ds.length / 2))
    let right ← sort (ds.drop (ds.length / 2))
    merge left right
termination_by ds.length
decreasing_by all_goals simp only [List.length_take, List.length_drop]; omega

/-- Sorting the empty list succeeds with no comparison. -/
@[simp] theorem Thom.sort_nil {sign : E → Int} {context : Ctx} :
    sort ([] : List (Descriptor E Ctx sign context)) = .ok [] := by
  unfold sort
  simp

/-- Sorting one descriptor succeeds with no comparison. -/
@[simp] theorem Thom.sort_singleton {sign : E → Int} {context : Ctx}
    (d : Descriptor E Ctx sign context) : sort [d] = .ok [d] := by
  unfold sort
  simp

private theorem Thom.merge_perm {sign : E → Int} {context : Ctx}
    {xs ys out : List (Descriptor E Ctx sign context)}
    (h : merge xs ys = .ok out) : out.Perm (xs ++ ys) := by
  induction xs generalizing ys out with
  | nil =>
    have he : out = ys := by simpa [merge] using h.symm
    simp [he]
  | cons x xs ihx =>
    induction ys generalizing out with
    | nil =>
      have he : out = x :: xs := by simpa [merge] using h.symm
      simp [he]
    | cons y ys ihy =>
      cases hc : x.fullOrder y with
      | none => simp [merge, hc] at h
      | some order =>
        cases order with
        | eq => simp [merge, hc] at h
        | lt =>
          cases hr : merge xs (y :: ys) with
          | error err => simp [merge, hc, hr] at h
          | ok rest =>
            have he : out = x :: rest := by simpa [merge, hc, hr] using h.symm
            subst he
            exact List.Perm.cons x (ihx hr)
        | gt =>
          cases hr : merge (x :: xs) ys with
          | error err => simp [merge, hc, hr] at h
          | ok rest =>
            have he : out = y :: rest := by simpa [merge, hc, hr] using h.symm
            subst he
            exact (List.Perm.cons y (ihy hr)).trans List.perm_middle.symm

private theorem Thom.merge_sorted {sign : E → Int} {context : Ctx}
    {xs ys out : List (Descriptor E Ctx sign context)}
    (hx : xs.Pairwise (fun a b => a.fullOrder b = some .lt))
    (hy : ys.Pairwise (fun a b => a.fullOrder b = some .lt))
    (h : merge xs ys = .ok out) : out.Pairwise (fun a b => a.fullOrder b = some .lt) := by
  induction xs generalizing ys out with
  | nil =>
    have he : out = ys := by simpa [merge] using h.symm
    rw [he]
    exact hy
  | cons x xs ihx =>
    induction ys generalizing out with
    | nil =>
      have he : out = x :: xs := by simpa [merge] using h.symm
      rw [he]
      exact hx
    | cons y ys ihy =>
      obtain ⟨hxh, hxt⟩ := List.pairwise_cons.mp hx
      obtain ⟨hyh, hyt⟩ := List.pairwise_cons.mp hy
      cases hc : x.fullOrder y with
      | none => simp [merge, hc] at h
      | some order =>
        cases order with
        | eq => simp [merge, hc] at h
        | lt =>
          cases hr : merge xs (y :: ys) with
          | error err => simp [merge, hc, hr] at h
          | ok rest =>
            have he : out = x :: rest := by simpa [merge, hc, hr] using h.symm
            subst he
            refine List.pairwise_cons.mpr ⟨?_, ihx hxt hy hr⟩
            intro z hz
            rcases List.mem_append.mp ((merge_perm hr).mem_iff.mp hz) with hz | hz
            · exact hxh z hz
            · rcases List.mem_cons.mp hz with rfl | hz
              · exact hc
              · exact Descriptor.fullOrder_trans hc (hyh z hz)
        | gt =>
          cases hr : merge (x :: xs) ys with
          | error err => simp [merge, hc, hr] at h
          | ok rest =>
            have he : out = y :: rest := by simpa [merge, hc, hr] using h.symm
            subst he
            refine List.pairwise_cons.mpr ⟨?_, ihy hyt hr⟩
            intro z hz
            have hyx := Descriptor.fullOrder_reverse hc
            rcases List.mem_append.mp ((merge_perm hr).mem_iff.mp hz) with hz | hz
            · rcases List.mem_cons.mp hz with rfl | hz
              · exact hyx
              · exact Descriptor.fullOrder_trans hyx (hxh z hz)
            · exact hyh z hz

private theorem Thom.merge_success {sign : E → Int} {context : Ctx}
    {xs ys : List (Descriptor E Ctx sign context)}
    (h : ∀ a ∈ xs, ∀ b ∈ ys, Comparable a b) : ∃ out, merge xs ys = .ok out := by
  induction xs generalizing ys with
  | nil => exact ⟨ys, by simp [merge]⟩
  | cons x xs ihx =>
    induction ys with
    | nil => exact ⟨x :: xs, by simp [merge]⟩
    | cons y ys ihy =>
      rcases h x (by simp) y (by simp) with hlt | hgt
      · obtain ⟨rest, hr⟩ := ihx (ys := y :: ys)
          (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b hb)
        exact ⟨x :: rest, by simp [merge, hlt, hr]⟩
      · obtain ⟨rest, hr⟩ := ihy (fun a ha b hb => h a ha b (List.mem_cons_of_mem _ hb))
        exact ⟨y :: rest, by simp [merge, hgt, hr]⟩

/-- Successful sorting preserves every descriptor and introduces none. -/
theorem Thom.sort_perm {sign : E → Int} {context : Ctx}
    {ds out : List (Descriptor E Ctx sign context)}
    (h : sort ds = .ok out) : out.Perm ds := by
  unfold sort at h
  split at h
  · have he : out = ds := by simpa using h.symm
    rw [he]
  · cases hl : sort (ds.take (ds.length / 2)) with
    | error err => simp [hl, bind, Except.bind] at h
    | ok left =>
      cases hr : sort (ds.drop (ds.length / 2)) with
      | error err => simp [hl, hr, bind, Except.bind] at h
      | ok right =>
        have hm : merge left right = .ok out := by simpa [hl, hr, bind, Except.bind] using h
        have hp := (sort_perm hl).append (sort_perm hr)
        rw [List.take_append_drop] at hp
        exact (merge_perm hm).trans hp
termination_by ds.length
decreasing_by all_goals simp only [List.length_take, List.length_drop]; omega

/-- Successful sorting is strictly sorted by the actual finite comparator. -/
theorem Thom.sort_sorted {sign : E → Int} {context : Ctx}
    {ds out : List (Descriptor E Ctx sign context)}
    (h : sort ds = .ok out) : out.Pairwise (fun a b => a.fullOrder b = some .lt) := by
  unfold sort at h
  split at h
  · rename_i hlen
    have he : out = ds := by simpa using h.symm
    rw [he]
    match ds, hlen with
    | [], _ => simp
    | [_], _ => simp
    | _ :: _ :: _, hlen => exact absurd hlen (by simp)
  · cases hl : sort (ds.take (ds.length / 2)) with
    | error err => simp [hl, bind, Except.bind] at h
    | ok left =>
      cases hr : sort (ds.drop (ds.length / 2)) with
      | error err => simp [hl, hr, bind, Except.bind] at h
      | ok right =>
        have hm : merge left right = .ok out := by simpa [hl, hr, bind, Except.bind] using h
        exact merge_sorted (sort_sorted hl) (sort_sorted hr) hm
termination_by ds.length
decreasing_by all_goals simp only [List.length_take, List.length_drop]; omega

/-- Sorting succeeds whenever every pair of descriptors compares strictly. -/
theorem Thom.sort_success {sign : E → Int} {context : Ctx}
    {ds : List (Descriptor E Ctx sign context)} (h : ds.Pairwise Comparable) :
    ∃ out, sort ds = .ok out := by
  unfold sort
  split
  · exact ⟨ds, rfl⟩
  · have hsplit : (ds.take (ds.length / 2) ++ ds.drop (ds.length / 2)).Pairwise Comparable := by
      rw [List.take_append_drop]
      exact h
    obtain ⟨hleft, hright, hcross⟩ := List.pairwise_append.mp hsplit
    obtain ⟨left, hl⟩ := sort_success hleft
    obtain ⟨right, hr⟩ := sort_success hright
    obtain ⟨out, hm⟩ := merge_success (xs := left) (ys := right) (fun a ha b hb =>
      hcross a ((sort_perm hl).mem_iff.mp ha) b ((sort_perm hr).mem_iff.mp hb))
    exact ⟨out, by simp [hl, hr, bind, Except.bind, hm]⟩
termination_by ds.length
decreasing_by all_goals simp only [List.length_take, List.length_drop]; omega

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

/-- Extract the rows of one checked full table as descriptors, in row order.
Only the count-one guard runs per row; domain/query replay and derivative
extraction are shared. -/
def Descriptor.extractTable {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true) :
    (rows : List (List Int × Nat)) →
    (∀ row ∈ rows, row ∈ (t.table hc).rows.toList) →
    Except BuildError (List (Descriptor E Ctx sign context))
  | [], _ => .ok []
  | row :: rows, hrows =>
    if hone : row.2 = 1 then
      match extractTable raw t hp hctx hc rows
          (fun row hr => hrows row (List.mem_cons_of_mem _ hr)) with
      | .ok rest => .ok (ofFullRow raw t hp hctx hc row (hrows row (by simp)) hone :: rest)
      | .error err => .error err
    else .error .system

/-- Enumerate rows from one checked full table and sort them by Thom's rule.
Domain/query replay and derivative extraction are shared. -/
def Descriptor.rootsFromTable {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    (rows : List (List Int × Nat)) (hrows : ∀ row ∈ rows, row ∈ (t.table hc).rows.toList) :
    Except BuildError (List (Descriptor E Ctx sign context)) :=
  match extractTable raw t hp hctx hc rows hrows with
  | .ok ds => Thom.sort ds
  | .error err => .error err

/-- Shared-table enumeration is extraction followed by the Thom merge sort. -/
theorem Descriptor.rootsFromTable_eq_sort {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    (rows : List (List Int × Nat)) (hrows : ∀ row ∈ rows, row ∈ (t.table hc).rows.toList) :
    rootsFromTable raw t hp hctx hc rows hrows =
      (extractTable raw t hp hctx hc rows hrows).bind Thom.sort := by
  unfold rootsFromTable
  cases extractTable raw t hp hctx hc rows hrows <;> rfl

/-- Empty shared-table extraction returns the empty descriptor list. -/
theorem Descriptor.rootsFromTable_nil {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    (hrows : ∀ row ∈ ([] : List (List Int × Nat)), row ∈ (t.table hc).rows.toList) :
    rootsFromTable raw t hp hctx hc [] hrows = .ok [] := by
  simp only [rootsFromTable, extractTable, Thom.sort_nil]

/-- Extraction of no rows succeeds with no descriptors. -/
@[simp] theorem Descriptor.extractTable_nil {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    (hrows : ∀ row ∈ ([] : List (List Int × Nat)), row ∈ (t.table hc).rows.toList) :
    extractTable raw t hp hctx hc [] hrows = .ok [] := by
  simp only [extractTable]

/-- A count-one row is extracted in front of the extraction of the remaining rows. -/
theorem Descriptor.extractTable_cons {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    (row : List Int × Nat) (rows : List (List Int × Nat))
    (hrows : ∀ r ∈ row :: rows, r ∈ (t.table hc).rows.toList) (hone : row.2 = 1) :
    extractTable raw t hp hctx hc (row :: rows) hrows =
      (extractTable raw t hp hctx hc rows
        (fun r hr => hrows r (List.mem_cons_of_mem _ hr))).map
        (ofFullRow raw t hp hctx hc row (hrows row (by simp)) hone :: ·) := by
  simp only [extractTable, hone, ↓reduceDIte]
  cases extractTable raw t hp hctx hc rows _ <;> rfl

/-- Shared-table extraction succeeds whenever every row has count one. -/
theorem Descriptor.extractTable_success {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    (rows : List (List Int × Nat)) (hrows : ∀ row ∈ rows, row ∈ (t.table hc).rows.toList)
    (hones : ∀ row ∈ rows, row.2 = 1) :
    ∃ ds, extractTable raw t hp hctx hc rows hrows = .ok ds := by
  induction rows with
  | nil => exact ⟨[], rfl⟩
  | cons row rows ih =>
    have hone := hones row (by simp)
    obtain ⟨rest, hr⟩ := ih (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
      (fun r hr => hones r (List.mem_cons_of_mem _ hr))
    exact ⟨ofFullRow raw t hp hctx hc row (hrows row (by simp)) hone :: rest,
      by simp only [extractTable, hone, ↓reduceDIte, hr]⟩

/-- Check every row against the complete replay and collect the descriptors,
in row order. An invented word or a count greater than one cannot become a
root descriptor. -/
def Descriptor.extract (sign : E → Int) (context : Ctx) (raw : RawDescriptor E Ctx)
    (t : Replay E Ctx) : List (List Int × Nat) →
      Except BuildError (List (Descriptor E Ctx sign context))
  | [] => .ok []
  | (signs, count) :: rows =>
    if count ≠ 1 then .error .system
    else match Descriptor.ofReplay? sign context (raw.full signs) t with
      | none => .error .replay
      | some d => match extract sign context raw t rows with
        | .ok ds => .ok (d :: ds)
        | .error err => .error err

/-- Convert a full table to count-one descriptors in Thom order. This helper
checks each raw descriptor against the same complete replay, so an invented
word or a count greater than one cannot become a root descriptor. -/
def Descriptor.rootsFrom (sign : E → Int) (context : Ctx) (raw : RawDescriptor E Ctx)
    (t : Replay E Ctx) (rows : List (List Int × Nat)) :
      Except BuildError (List (Descriptor E Ctx sign context)) :=
  match extract sign context raw t rows with
  | .ok ds => Thom.sort ds
  | .error err => .error err

/-- Shared extraction is exactly the literal per-descriptor checking path,
including its diagnostics, on rows of the accepted full table. -/
theorem Descriptor.extractTable_eq {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    (rows : List (List Int × Nat)) (hrows : ∀ row ∈ rows, row ∈ (t.table hc).rows.toList) :
    extractTable raw t hp hctx hc rows hrows = extract sign context raw t rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨signs, count⟩ := row
    by_cases hone : count = 1
    · subst count
      simp only [extractTable, extract, ne_eq, not_true_eq_false,
        ↓reduceDIte, ↓reduceIte]
      rw [ofReplay_ofFullRow raw t hp hctx hc (signs, 1) (hrows _ (by simp)) rfl]
      simp only [ih]
    · simp only [extractTable, extract, hone, ne_eq, not_false_eq_true,
        ↓reduceDIte, ↓reduceIte]

/-- Shared extraction is exactly the literal per-descriptor checking path,
including its ordering and diagnostics, on rows of the accepted full table. -/
theorem Descriptor.rootsFromTable_eq {sign : E → Int} {context : Ctx}
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx)
    (hp : 0 < raw.head.natDegree) (hctx : raw.context = context)
    (hc : t.check sign context raw.head raw.lower raw.upper (raw.full []).queries = true)
    (rows : List (List Int × Nat)) (hrows : ∀ row ∈ rows, row ∈ (t.table hc).rows.toList) :
    rootsFromTable raw t hp hctx hc rows hrows = rootsFrom sign context raw t rows := by
  simp only [rootsFromTable, rootsFrom, extractTable_eq]

/-- Successful extraction keeps exactly the rows' encoding words, in order. -/
theorem Descriptor.extract_signs (sign : E → Int) (context : Ctx)
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx) {rows : List (List Int × Nat)}
    {ds : List (Descriptor E Ctx sign context)}
    (h : extract sign context raw t rows = .ok ds) :
    ds.map (fun d => d.raw.signs) = rows.map Prod.fst := by
  induction rows generalizing ds with
  | nil =>
    have he : ds = [] := by simpa [extract] using h.symm
    simp [he]
  | cons row rows ih =>
    obtain ⟨signs, count⟩ := row
    by_cases hn : count ≠ 1
    · simp [extract, hn] at h
    · cases hd : ofReplay? sign context (raw.full signs) t with
      | none => simp [extract, hn, hd] at h
      | some d =>
        cases hr : extract sign context raw t rows with
        | error err => simp [extract, hn, hd, hr] at h
        | ok rest =>
          have he : ds = d :: rest := by simpa [extract, hn, hd, hr] using h.symm
          have hs : d.raw.signs = signs := by rw [ofReplay_raw hd]; rfl
          simp [he, hs, ih hr]

/-- Every row accepted by extraction has count one. -/
theorem Descriptor.extract_counts (sign : E → Int) (context : Ctx)
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx) {rows : List (List Int × Nat)}
    {ds : List (Descriptor E Ctx sign context)}
    (h : extract sign context raw t rows = .ok ds) :
    ∀ row ∈ rows, row.2 = 1 := by
  induction rows generalizing ds with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨signs, count⟩ := row
    by_cases hn : count ≠ 1
    · simp [extract, hn] at h
    · cases hd : ofReplay? sign context (raw.full signs) t with
      | none => simp [extract, hn, hd] at h
      | some d =>
        cases hr : extract sign context raw t rows with
        | error err => simp [extract, hn, hd, hr] at h
        | ok rest =>
          intro row hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact Classical.byContradiction hn
          · exact ih hr row hm

/-- Every extracted descriptor retains the caller's literal domain and the
canonical full derivative slots. -/
theorem Descriptor.extract_raw (sign : E → Int) (context : Ctx)
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx) {rows : List (List Int × Nat)}
    {ds : List (Descriptor E Ctx sign context)}
    (h : extract sign context raw t rows = .ok ds) :
    ∀ d ∈ ds, ∃ signs, d.raw = raw.full signs := by
  induction rows generalizing ds with
  | nil =>
    have he : ds = [] := by simpa [extract] using h.symm
    simp [he]
  | cons row rows ih =>
    obtain ⟨signs, count⟩ := row
    by_cases hn : count ≠ 1
    · simp [extract, hn] at h
    · cases hd : ofReplay? sign context (raw.full signs) t with
      | none => simp [extract, hn, hd] at h
      | some d =>
        cases hr : extract sign context raw t rows with
        | error err => simp [extract, hn, hd, hr] at h
        | ok rest =>
          have he : ds = d :: rest := by simpa [extract, hn, hd, hr] using h.symm
          intro e hm
          rw [he] at hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨signs, ofReplay_raw hd⟩
          · exact ih hr e hm

private theorem Descriptor.rootsFrom_extract {sign : E → Int} {context : Ctx}
    {raw : RawDescriptor E Ctx} {t : Replay E Ctx} {rows : List (List Int × Nat)}
    {out : List (Descriptor E Ctx sign context)}
    (h : rootsFrom sign context raw t rows = .ok out) :
    ∃ ds, extract sign context raw t rows = .ok ds ∧ Thom.sort ds = .ok out := by
  unfold rootsFrom at h
  split at h
  · rename_i ds hds
    exact ⟨ds, hds, h⟩
  · cases h

/-- Successful root-list construction keeps exactly the table's encoding
words. It cannot drop a difficult row or add a guessed root while sorting. -/
theorem Descriptor.rootsFrom_perm (sign : E → Int) (context : Ctx)
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx) {rows : List (List Int × Nat)}
    {out : List (Descriptor E Ctx sign context)}
    (h : rootsFrom sign context raw t rows = .ok out) :
    (out.map fun d => d.raw.signs).Perm (rows.map Prod.fst) := by
  obtain ⟨ds, hds, hs⟩ := rootsFrom_extract h
  rw [← extract_signs sign context raw t hds]
  exact (Thom.sort_perm hs).map _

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
  obtain ⟨ds, hds, _⟩ := rootsFrom_extract h
  exact extract_counts sign context raw t hds

/-- Every extracted descriptor retains the caller's literal domain and the
canonical full derivative slots. Sorting changes only its list position. -/
theorem Descriptor.rootsFrom_raw (sign : E → Int) (context : Ctx)
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx) {rows : List (List Int × Nat)}
    {out : List (Descriptor E Ctx sign context)}
    (h : rootsFrom sign context raw t rows = .ok out) :
    ∀ d ∈ out, ∃ signs, d.raw = raw.full signs := by
  obtain ⟨ds, hds, hs⟩ := rootsFrom_extract h
  intro d hd
  exact extract_raw sign context raw t hds d ((Thom.sort_perm hs).mem_iff.mp hd)

/-- Successful enumeration is strictly sorted by the actual finite comparator.
The companion identifies this order with the mathematical root order. -/
theorem Descriptor.rootsFrom_sorted (sign : E → Int) (context : Ctx)
    (raw : RawDescriptor E Ctx) (t : Replay E Ctx) {rows : List (List Int × Nat)}
    {out : List (Descriptor E Ctx sign context)}
    (h : rootsFrom sign context raw t rows = .ok out) :
    out.Pairwise (fun a b => a.fullOrder b = some .lt) := by
  obtain ⟨_, _, hs⟩ := rootsFrom_extract h
  exact Thom.sort_sorted hs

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
    · simp only [ht, Replay.table_rows, hr, hp, ↓reduceDIte, rootsFromTable, extractTable, Thom.sort_nil]
    · simp only [ht, Replay.table_rows, hr, hp, ↓reduceDIte, rootsFrom, extract, Thom.sort_nil]

/-- A full table with one unit-count row makes enumeration succeed. Sorting
one descriptor requires no Thom ordering theorem. -/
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
    simp [ht, Replay.table_rows, hr, hp, rootsFromTable, extractTable, hone]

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
