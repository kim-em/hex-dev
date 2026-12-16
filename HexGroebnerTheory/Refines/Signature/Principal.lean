/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Signature.Cover
public import HexGroebnerTheory.Refines.Queue
public import HexGroebnerTheory.Refines.Compare
public import HexGroebnerTheory.Refines.MatrixBytes
public import HexGroebnerTheory.Refines.Packed
public import HexGroebnerTheory.Refines.Normalize
public import HexGroebnerTheory.Refines.Signature.Rank
public import HexGroebnerTheory.Refines.Signature.Syzygies
public import HexGroebner.Signature.Pairs
import all HexGroebner.Native
import all HexGroebner.Runtime
import all HexGroebner.Signature.Basic
import all HexGroebner.Signature.Pairs

@[expose] public section

/-! Principal syzygies and basis growth of signature F4.

For a labelled polynomial `(u, g)` of signature `s` and a generator `fⱼ`, the
principal syzygy `fⱼ·u − g·eⱼ` has signature the larger of `lm(fⱼ)·s` and
`lm(g)·eⱼ` when they differ (`Syzygy.principal_left`,
`Syzygy.principal_right`); both follow from the Koszul syzygy of `(s, g)` and
the generator label `(eⱼ, fⱼ)`. The two module terms share the factor
`lm(fⱼ)`, so they compare as `(lm g, j)` against `(sc(s), index s)`
(`principal_lt_iff`), the comparison `State.principal` makes on Schreyer
monomials; `comparePrincipal_eq` identifies that comparison with the Schreyer
order of the two terms.

On the executable side, `query` decodes to the coordinatewise sum of the
exponents (`query_spec`); `State.addSyzygy` changes only the syzygy sets and
the statistics (`addSyzygy_frame`); a successful `State.principal` is a run of
one step per generator (`principal_trace`, `principal_frame`), each either
skipped, when the two terms are the same module term, or one successful
`addSyzygy` of the larger term. On syzygy sets this means each final set
covers its old members and every principal vector inserted into its index, and
consists of old members and such vectors (`principal_sets`). A successful
`State.push` appends the element and its label, packed leading and Schreyer
vectors and member entry, then ranks it (`push_spec`); with valid ranks for the
old elements and a total preorder of the grown ratios, the ranks are valid for
the new element too (`push_rank`), and the sizes of the parallel arrays and the
member lists stay aligned with the element count (`push_aligned`). Under
coherent decoding, the vector `State.principal` inserts is the Schreyer
monomial of a genuine syzygy (`principal_syzygy`). -/

namespace HexGroebnerTheory.Signature
open MvPolynomial Term Label

variable {σ : Type*} {K : Type*} [Field K] {m : MonomialOrder σ} {r : ℕ}
  {f : Fin r → MvPolynomial σ K}

/-- The principal syzygy `fⱼ·u − g·eⱼ` when `lm(g)·eⱼ < lm(fⱼ)·s`: its signature
is `lm(fⱼ)·s`. -/
theorem Syzygy.principal_left {s : Term m f} {g : MvPolynomial σ K} (hg : g ≠ 0)
    (h : Labelled m f s g) {j : Fin r} (hj : f j ≠ 0)
    (hlt : Term.shift (m.degree g) (⟨j, 0⟩ : Term m f) < Term.shift (m.degree (f j)) s) :
    Syzygy m f (Term.shift (m.degree (f j)) s) :=
  Syzygy.koszul (x := ⟨s, g⟩) (y := ⟨⟨j, 0⟩, f j⟩) ⟨hg, h⟩ ⟨hj, labelled_single j⟩ hlt

/-- The principal syzygy `fⱼ·u − g·eⱼ` when `lm(fⱼ)·s < lm(g)·eⱼ`: its signature
is `lm(g)·eⱼ`. -/
theorem Syzygy.principal_right {s : Term m f} {g : MvPolynomial σ K} (hg : g ≠ 0)
    (h : Labelled m f s g) {j : Fin r} (hj : f j ≠ 0)
    (hlt : Term.shift (m.degree (f j)) s < Term.shift (m.degree g) (⟨j, 0⟩ : Term m f)) :
    Syzygy m f ⟨j, m.degree g⟩ := by
  have := Syzygy.koszul (x := ⟨⟨j, 0⟩, f j⟩) (y := ⟨s, g⟩) ⟨hj, labelled_single j⟩ ⟨hg, h⟩ hlt
  simpa [Term.shift] using this

/-- The comparison of the two principal terms after cancelling `lm(fⱼ)`. -/
theorem principal_lt_iff (s : Term m f) (g : MvPolynomial σ K) (j : Fin r) :
    shift (m.degree g) (⟨j, 0⟩ : Term m f) < shift (m.degree (f j)) s ↔
      m.toSyn (m.degree g) < m.toSyn s.schreyer ∨
        (m.degree g = s.schreyer ∧ j < s.index) := by
  rw [lt_iff]
  simp only [shift_index, shift_mono, add_zero, schreyer]
  have e1 : m.toSyn (m.degree g + m.degree (f j)) =
      m.toSyn (m.degree (f j)) + m.toSyn (m.degree g) := by rw [map_add, add_comm]
  have e2 : m.toSyn (m.degree (f j) + s.mono + m.degree (f s.index)) =
      m.toSyn (m.degree (f j)) + m.toSyn (s.mono + m.degree (f s.index)) := by
    rw [add_assoc, map_add]
  rw [e1, e2, add_lt_add_iff_left, add_right_inj, m.toSyn.injective.eq_iff]

/-- The comparison of the two principal terms after cancelling `lm(fⱼ)`, other side. -/
theorem principal_gt_iff (s : Term m f) (g : MvPolynomial σ K) (j : Fin r) :
    shift (m.degree (f j)) s < shift (m.degree g) (⟨j, 0⟩ : Term m f) ↔
      m.toSyn s.schreyer < m.toSyn (m.degree g) ∨
        (s.schreyer = m.degree g ∧ s.index < j) := by
  rw [lt_iff]
  simp only [shift_index, shift_mono, add_zero, schreyer]
  have e1 : m.toSyn (m.degree g + m.degree (f j)) =
      m.toSyn (m.degree (f j)) + m.toSyn (m.degree g) := by rw [map_add, add_comm]
  have e2 : m.toSyn (m.degree (f j) + s.mono + m.degree (f s.index)) =
      m.toSyn (m.degree (f j)) + m.toSyn (s.mono + m.degree (f s.index)) := by
    rw [add_assoc, map_add]
  rw [e1, e2, add_lt_add_iff_left, add_right_inj, m.toSyn.injective.eq_iff]

end HexGroebnerTheory.Signature

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature Hex.Groebner.Computation Queue

/-- `q` is the `u64` query vector of the product of the arena monomials `ids`. -/
def QueryOf (table : MonomialTable) (ids : Array Nat) (q : ByteArray) : Prop :=
  q.size = 8 * table.arity ∧ ∀ v < table.arity,
    Native.read q 8 (8 * v) = (ids.toList.map fun a => (table.exponent a v).toNat).sum

/-- `b` is the packed `u32` exponent vector of the product of the arena monomials `ids`. -/
def PackOf (table : MonomialTable) (ids : Array Nat) (b : ByteArray) : Prop :=
  b.size = 4 * table.arity ∧ ∀ v < table.arity,
    Native.read b 4 (4 * v) = (ids.toList.map fun a => (table.exponent a v).toNat).sum

private theorem foldl_sum (ids : Array Nat) (g : Nat → Nat) :
    ids.foldl (fun e a => e + g a) 0 = (ids.toList.map g).sum := by
  rw [← Array.foldl_toList]
  suffices ∀ (l : List Nat) (c : Nat), l.foldl (fun e a => e + g a) c = c + (l.map g).sum by
    simpa using this ids.toList 0
  intro l
  induction l with
  | nil => simp
  | cons x l ih => intro c; simp [ih]; omega

open Native.Vectors in
/-- `queryFrom` appends the query words of coordinates `i, …, i + n - 1`. -/
private theorem queryFrom_spec {table : MonomialTable} {ids : Array Nat} :
    ∀ (n i : Nat) (out q : ByteArray), queryFrom table ids n i out = some q →
      out.size = 8 * i → (∀ v < i, Native.read out 8 (8 * v) =
        (ids.toList.map fun a => (table.exponent a v).toNat).sum) →
      q.size = 8 * (i + n) ∧ ∀ v < i + n, Native.read q 8 (8 * v) =
        (ids.toList.map fun a => (table.exponent a v).toNat).sum := by
  intro n
  induction n with
  | zero =>
    intro i out q h hsize hread
    simp only [queryFrom, Option.some.injEq] at h
    subst h
    exact ⟨hsize, hread⟩
  | succ n ih =>
    intro i out q h hsize hread
    simp only [queryFrom] at h
    split at h
    · simp at h
    · rename_i hlt
      have hsum : sum table ids i = (ids.toList.map fun a => (table.exponent a i).toNat).sum :=
        foldl_sum ids fun a => (table.exponent a i).toNat
      rw [hsum] at hlt h
      have hb : (out ++ { data := Array.replicate 8 0 }).size = out.size + 8 := by
        rw [ByteArray.size_append]; rfl
      have := ih (i + 1) _ q h (by rw [Native.size_write, hb, hsize]; omega) (fun v hv => ?_)
      · exact ⟨by rw [this.1]; omega, fun v hv => this.2 v (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
      · rw [MatrixBytes.read_write_disjoint _ _ _ _ _ _ (by omega),
          Buffer.read_append_left (by omega), hread v hv]
      · rw [← hsize, MatrixBytes.read_write_self _ _ _ _ (by omega),
          Nat.mod_eq_of_lt (by norm_num; omega)]

/-- A successful `query` leaves the workspace unchanged and returns the query vector. -/
theorem query_spec {table : MonomialTable} {ids : Array Nat} {s s' : Workspace} {q : ByteArray}
    (h : (query table ids).run.run s = (.ok q, s')) : s' = s ∧ QueryOf table ids q := by
  unfold query at h
  split at h
  · rename_i out hout
    simp only [pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Native.Vectors.query, Native.Vectors.queryPortable] at hout
    have := queryFrom_spec _ _ _ _ hout rfl (by simp)
    exact ⟨rfl, by simpa using this.1, by simpa using this.2⟩
  · simp only [throw_ok] at h

open Native.Vectors in
/-- `packFrom` appends the packed words of coordinates `i, …, i + n - 1`. -/
private theorem packFrom_spec {table : MonomialTable} {ids : Array Nat} :
    ∀ (n i : Nat) (out b : ByteArray), packFrom table ids n i out = some b →
      out.size = 4 * i → (∀ v < i, Native.read out 4 (4 * v) =
        (ids.toList.map fun a => (table.exponent a v).toNat).sum) →
      b.size = 4 * (i + n) ∧ ∀ v < i + n, Native.read b 4 (4 * v) =
        (ids.toList.map fun a => (table.exponent a v).toNat).sum := by
  intro n
  induction n with
  | zero =>
    intro i out b h hsize hread
    simp only [packFrom, Option.some.injEq] at h
    subst h
    exact ⟨hsize, hread⟩
  | succ n ih =>
    intro i out b h hsize hread
    simp only [packFrom] at h
    split at h
    · simp at h
    · rename_i hlt
      have hsum : sum table ids i = (ids.toList.map fun a => (table.exponent a i).toNat).sum :=
        foldl_sum ids fun a => (table.exponent a i).toNat
      rw [hsum] at hlt h
      rw [Buffer.push32_eq] at h
      have := ih (i + 1) _ b h (by rw [MatrixBytes.size_push, hsize]; omega) (fun v hv => ?_)
      · exact ⟨by rw [this.1]; omega, fun v hv => this.2 v (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
      · rw [MatrixBytes.read_push_lt _ _ _ _ _ (by omega), hread v hv]
      · rw [← hsize, MatrixBytes.read_push_self, Nat.mod_eq_of_lt (by norm_num; omega)]

/-- A successful `pack` leaves the workspace unchanged and returns the packed vector. -/
theorem pack_spec {table : MonomialTable} {ids : Array Nat} {s s' : Workspace} {b : ByteArray}
    (h : (pack table ids).run.run s = (.ok b, s')) : s' = s ∧ PackOf table ids b := by
  unfold pack at h
  split at h
  · rename_i out hout
    simp only [pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Native.Vectors.pack, Native.Vectors.packPortable] at hout
    have := packFrom_spec _ _ _ _ hout rfl (by simp)
    exact ⟨rfl, by simpa using this.1, by simpa using this.2⟩
  · simp only [throw_ok] at h

/-- `State.addSyzygy` changes only the syzygy sets of the state, and keeps the arena. -/
theorem addSyzygy_frame {context : Context} {limits : Limits} {state state' : State}
    {index : Nat} {q : ByteArray} {s s' : Workspace}
    (h : (state.addSyzygy context limits index q).run.run s = (.ok state', s')) :
    (∃ sets, state' = { state with syzygies := sets }) ∧ s'.table = s.table := by
  obtain ⟨ht, set, set', inserted, -, -, -, -, -, rfl⟩ := State.addSyzygy_spec h
  refine ⟨?_, ht⟩
  cases inserted
  · exact ⟨state.syzygies, rfl⟩
  · exact ⟨_, rfl⟩

/-- The comparison `State.principal` makes for generator `j`: element `n`'s
Schreyer monomial against its leading monomial, with ties broken by comparing
its label index with `j`. -/
def comparePrincipal (table : MonomialTable) (order : TermOrder) (state : State) (n j : Nat) :
    Ordering :=
  let c0 := table.compare order (state.labels.schreyerAt n) (state.leadingAt n)
  if c0 != .eq then c0 else Ord.compare (state.labels.indexAt n) j

/-- One generator step of `State.principal` for element `n` of `state`, over the
arena `table`, from `(st, w)` to `(st', w')`: skipped when both principal terms
are the same module term, otherwise a charge followed by one successful
`addSyzygy` of the larger term, `lm(fⱼ)·sig` into the index of `n` or
`lm(g)·eⱼ` into index `j`. -/
def PrincipalStep (context : Context) (limits : Limits) (table : MonomialTable) (state : State)
    (n j : Nat) (st st' : State) (w w' : Workspace) : Prop :=
  match comparePrincipal table context.order state n j with
  | .eq => st' = st ∧ w' = w
  | .gt => ∃ w₁ q, WorkOnly w w₁ ∧
      QueryOf table #[state.leading[j]!, state.labels.schreyerAt n] q ∧
      (st.addSyzygy context limits (state.labels.indexAt n) q).run.run w₁ = (.ok st', w')
  | .lt => ∃ w₁ q, WorkOnly w w₁ ∧ QueryOf table #[state.leadingAt n, state.leading[j]!] q ∧
      (st.addSyzygy context limits j q).run.run w₁ = (.ok st', w')

/-- A successful `State.principal` of element `n` is a run of one
`PrincipalStep` per generator `j < state.generators`, over the arena of the
initial workspace: states `st` and workspaces `ws` from `state` and a charge of
`s` to `state'` and `s'`. -/
theorem principal_trace {context : Context} {limits : Limits} {state state' : State} {n : Nat}
    {s s' : Workspace} (h : (state.principal context limits n).run.run s = (.ok state', s')) :
    ∃ (st : Nat → State) (ws : Nat → Workspace), WorkOnly s (ws 0) ∧ st 0 = state ∧
      st state.generators = state' ∧ ws state.generators = s' ∧
      ∀ j < state.generators,
        PrincipalStep context limits s.table state n j (st j) (st (j + 1)) (ws j) (ws (j + 1)) := by
  unfold State.principal at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, bind_ok, pure_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, s₁, hsp, _, s₂, hloop, rfl, rfl⟩ := h
  have hw := (spend_workOnly hsp).1
  have inv := forIn_inv (fun pref (cur : State) t => ∃ (st : Nat → State) (ws : Nat → Workspace),
      WorkOnly s (ws 0) ∧ st 0 = state ∧ st pref.length = cur ∧ ws pref.length = t ∧
      t.table = s.table ∧ cur.leading = state.leading ∧
      ∀ j < pref.length,
        PrincipalStep context limits s.table state n j (st j) (st (j + 1)) (ws j) (ws (j + 1)))
    ?_ ⟨fun _ => state, fun _ => s₁, hw, rfl, rfl, rfl, hw.table, rfl, by simp⟩ hloop
  · obtain ⟨st, ws, h0, hs0, hst, hws, -, -, hsteps⟩ := inv
    simp only [List.length_range'] at hst hws hsteps
    exact ⟨st, ws, h0, hs0, hst, hws, hsteps⟩
  · rintro pref x suff hxs cur t r t' ⟨st, ws, h0, hs0, hst, hws, htab, hlead, hsteps⟩ hbody
    obtain ⟨rfl, -⟩ := range_split hxs
    have e : (if (s.table.compare context.order (state.labels.schreyerAt n) (state.leadingAt n) !=
          Ordering.eq) = true then
        s.table.compare context.order (state.labels.schreyerAt n) (state.leadingAt n)
        else compare (state.labels.indexAt n) pref.length) =
        comparePrincipal s.table context.order state n pref.length := rfl
    rw [e] at hbody
    -- Extend the trace by one step to `(cur', t')`.
    have extend : ∀ (cur' : State) (t' : Workspace), t'.table = s.table →
        cur'.leading = state.leading →
        PrincipalStep context limits s.table state n pref.length cur cur' t t' →
        ∃ (st : Nat → State) (ws : Nat → Workspace),
          WorkOnly s (ws 0) ∧ st 0 = state ∧ st (pref ++ [pref.length]).length = cur' ∧
          ws (pref ++ [pref.length]).length = t' ∧ t'.table = s.table ∧
          cur'.leading = state.leading ∧ ∀ j < (pref ++ [pref.length]).length,
            PrincipalStep context limits s.table state n j (st j) (st (j + 1)) (ws j)
              (ws (j + 1)) := by
      intro cur' t' ht hl hstep
      refine ⟨fun i => if i = pref.length + 1 then cur' else st i,
        fun i => if i = pref.length + 1 then t' else ws i, by simpa using h0, by simpa using hs0,
        by simp, by simp, ht, hl, fun j hj => ?_⟩
      simp only [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · simp only [show j ≠ pref.length + 1 by omega, show j + 1 ≠ pref.length + 1 by omega,
          ite_false]
        exact hsteps j hj
      · simp only [show pref.length ≠ pref.length + 1 by omega, ite_false, ite_true]
        rw [hst, hws]; exact hstep
    cases hc : comparePrincipal s.table context.order state n pref.length
    · -- `.lt`
      simp only [hc, reduceCtorEq, beq_iff_eq, ite_false, bind_ok, get_ok] at hbody
      obtain ⟨_, w₁, hsp, _, _, ⟨rfl, rfl⟩, q, w₂, hq, cur', t₂, hadd, rfl, rfl⟩ := hbody
      obtain ⟨rfl, hq⟩ := query_spec hq
      have hw₁ := (spend_workOnly hsp).1
      obtain ⟨⟨sets, rfl⟩, ht⟩ := addSyzygy_frame hadd
      rw [hw₁.table, htab] at hq
      refine extend _ _ (by rw [ht, hw₁.table, htab]) hlead ?_
      simp only [PrincipalStep, hc]
      rw [← hlead]
      exact ⟨_, q, hw₁, hq, hadd⟩
    · -- `.eq`
      simp only [hc, beq_self_eq_true, ite_true, pure_ok] at hbody
      obtain ⟨rfl, rfl⟩ := hbody
      refine extend _ _ htab hlead ?_
      simp [PrincipalStep, hc]
    · -- `.gt`
      simp only [hc, reduceCtorEq, beq_iff_eq, ite_false, ite_true, bind_ok, get_ok] at hbody
      obtain ⟨_, w₁, hsp, _, _, ⟨rfl, rfl⟩, q, w₂, hq, cur', t₂, hadd, rfl, rfl⟩ := hbody
      obtain ⟨rfl, hq⟩ := query_spec hq
      have hw₁ := (spend_workOnly hsp).1
      obtain ⟨⟨sets, rfl⟩, ht⟩ := addSyzygy_frame hadd
      rw [hw₁.table, htab] at hq
      refine extend _ _ (by rw [ht, hw₁.table, htab]) hlead ?_
      simp only [PrincipalStep, hc]
      rw [← hlead]
      exact ⟨_, q, hw₁, hq, hadd⟩

/-- `comparePrincipal` is the comparison of the principal terms `lm(fⱼ)·s` and
`lm(g)·eⱼ` of a labelled element `(s, g)` whose stored index, Schreyer
monomial and leading monomial denote `s` and `lm g`. -/
theorem comparePrincipal_eq {context : Context} {T : MonomialTable}
    (hT : Coherent T context.variables) {K : Type*} [Field K] {r : Nat}
    {f : Fin r → MvPolynomial (Fin context.variables) K} {state : State} {n : Nat}
    (s : HexGroebnerTheory.Signature.Term (order context) f)
    (g : MvPolynomial (Fin context.variables) K) (j : Fin r)
    (hidx : s.index.val = state.labels.indexAt n)
    (hsc : mono T context.variables (state.labels.schreyerAt n) = s.schreyer)
    (hlead : mono T context.variables (state.leadingAt n) = (order context).degree g) :
    comparePrincipal T context.order state n j =
      compare (HexGroebnerTheory.Signature.Term.shift ((order context).degree (f j)) s)
        (HexGroebnerTheory.Signature.Term.shift ((order context).degree g) ⟨j, 0⟩) := by
  have hlt := HexGroebnerTheory.Signature.principal_lt_iff s g j
  have hgt := HexGroebnerTheory.Signature.principal_gt_iff s g j
  have c_lt := compare_lt hT (state.labels.schreyerAt n) (state.leadingAt n)
  have c_gt := compare_gt hT (state.labels.schreyerAt n) (state.leadingAt n)
  have c_eq := compare_eq_iff_mono hT context.order (state.labels.schreyerAt n) (state.leadingAt n)
  rw [hsc, hlead] at c_lt c_gt c_eq
  unfold comparePrincipal
  simp only
  cases hc : T.compare context.order (state.labels.schreyerAt n) (state.leadingAt n)
  · have h := c_lt.mp hc
    simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
    exact (compare_lt_iff_lt.mpr (hgt.mpr (.inl h))).symm
  · have h := c_eq.mp hc
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    rcases lt_trichotomy s.index j with hj | rfl | hj
    · rw [compare_lt_iff_lt.mpr (hgt.mpr (.inr ⟨h, hj⟩))]
      exact Nat.compare_eq_lt.mpr (hidx ▸ hj)
    · rw [← hidx, (compare_eq_iff_eq.mpr rfl : compare s.index.val s.index.val = .eq)]
      symm
      rw [compare_eq_iff_eq]
      apply le_antisymm
      · exact not_lt.mp fun h' => by
          rcases hlt.mp h' with h' | h'
          · exact lt_irrefl _ (h ▸ h')
          · exact lt_irrefl _ h'.2
      · exact not_lt.mp fun h' => by
          rcases hgt.mp h' with h' | h'
          · exact lt_irrefl _ (h ▸ h')
          · exact lt_irrefl _ h'.2
    · rw [compare_gt_iff_gt.mpr (hlt.mpr (.inr ⟨h.symm, hj⟩))]
      exact Nat.compare_eq_gt.mpr (hidx ▸ hj)
  · have h := c_gt.mp hc
    simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
    exact (compare_gt_iff_gt.mpr (hlt.mpr (.inl h))).symm

/-- The labels with one label `(index, multiplier, schreyer)` appended, as
`Labels.push` builds them. -/
def snoc (labels : Labels) (index multiplier schreyer : Nat) : Labels :=
  { index := Packed.push .u32 labels.index index.toUInt64
    multiplier := Packed.push .u32 labels.multiplier multiplier.toUInt64
    schreyer := Packed.push .u32 labels.schreyer schreyer.toUInt64 }

/-- A successful `Labels.push` checks that the index, multiplier and Schreyer
identifier fit `u32`, returns `snoc`, and keeps the arena. -/
theorem labels_push {limits : Limits} {labels labels' : Labels} {index multiplier schreyer : Nat}
    {s s' : Workspace}
    (h : (labels.push limits index multiplier schreyer).run.run s = (.ok labels', s')) :
    index ≤ 4294967295 ∧ multiplier ≤ 4294967295 ∧ schreyer ≤ 4294967295 ∧
      labels' = snoc labels index multiplier schreyer ∧ s'.table = s.table := by
  unfold Labels.push at h
  split at h
  · simp only [bind_ok, throw_ok, false_and, exists_false] at h
  · rename_i hb
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hb
    simp only [bind_ok, pure_ok] at h
    obtain ⟨_, t, ha, rfl, rfl⟩ := h
    exact ⟨hb.1.1, hb.1.2, hb.2, rfl, (Normalize.allocate_ok ha).1⟩

/-- Labels of `snoc` on aligned buffers of `k` labels: earlier labels are kept
and label `k` is the appended one. -/
theorem snoc_at {labels : Labels} {k index multiplier schreyer : Nat}
    (hi : labels.index.size = 4 * k) (hm : labels.multiplier.size = 4 * k)
    (hs : labels.schreyer.size = 4 * k) (hix : index ≤ 4294967295)
    (hmul : multiplier ≤ 4294967295) (hsc : schreyer ≤ 4294967295) {i : Nat} (hik : i ≤ k) :
    (snoc labels index multiplier schreyer).indexAt i =
        (if i < k then labels.indexAt i else index) ∧
      (snoc labels index multiplier schreyer).multiplierAt i =
        (if i < k then labels.multiplierAt i else multiplier) ∧
      (snoc labels index multiplier schreyer).schreyerAt i =
        (if i < k then labels.schreyerAt i else schreyer) := by
  have fit : ∀ x : Nat, x ≤ 4294967295 → x.toUInt64.toNat < 2 ^ (8 * Width.u32.bytes) := by
    intro x hx; simp [Width.bytes]; omega
  have val : ∀ x : Nat, x ≤ 4294967295 → x.toUInt64.toNat = x := by
    intro x hx; simp; omega
  simp only [snoc, Labels.indexAt, Labels.multiplierAt, Labels.schreyerAt]
  rw [Bytes.read_push Width.u32 (by simpa [Width.bytes] using hi) (fit _ hix) hik,
    Bytes.read_push Width.u32 (by simpa [Width.bytes] using hm) (fit _ hmul) hik,
    Bytes.read_push Width.u32 (by simpa [Width.bytes] using hs) (fit _ hsc) hik]
  split <;> simp [val _ hix, val _ hmul, val _ hsc]

/-- A successful `State.push` appends the element and its label, the packed
leading and Schreyer vectors and the member entry, then ranks the new element;
the arena is unchanged up to the ranking. -/
theorem push_spec {context : Context} {limits : Limits} {state state' : State}
    {g : BasisElement} {index multiplier schreyer : Nat} {s s' : Workspace}
    (h : (state.push context limits g index multiplier schreyer).run.run s = (.ok state', s')) :
    state.basis.size < limits.basis ∧ index ≤ 4294967295 ∧ multiplier ≤ 4294967295 ∧
      schreyer ≤ 4294967295 ∧
      ∃ a b w, PackOf s.table #[g.polynomial.monomial 0] a ∧ PackOf s.table #[schreyer] b ∧
        w.table = s.table ∧
        (State.rankNewest context limits
          { state with basis := state.basis.push g,
                       labels := snoc state.labels index multiplier schreyer,
                       leads := state.leads ++ a, sigs := state.sigs ++ b,
                       members := state.members.modify index (·.push state.basis.size) }).run.run
          w =
          (.ok state', s') := by
  unfold State.push at h
  simp only at h
  split at h
  · simp only [bind_ok, throw_ok, false_and, exists_false] at h
  · rename_i hb
    simp only [bind_ok, get_ok] at h
    obtain ⟨labels, t₁, hl, u, t₂, ⟨hu, hu'⟩, _, t₃, ha, a, t₄, hpa, b, t₅, hpb, _, t₆, hbump,
      h⟩ := h
    subst hu hu'
    obtain ⟨h1, h2, h3, rfl, ht1⟩ := labels_push hl
    obtain ⟨rfl, hA⟩ := pack_spec hpa
    obtain ⟨rfl, hB⟩ := pack_spec hpb
    have ht3 := (Normalize.allocate_ok ha).1
    simp only [State.bump, modify_ok] at hbump
    subst hbump
    rw [ht1] at hA hB
    exact ⟨by omega, h1, h2, h3, a, b, _, hA, hB, by rw [ht3, ht1], h⟩

/-- A successful `State.principal` changes only the syzygy sets, and keeps the arena. -/
theorem principal_frame {context : Context} {limits : Limits} {state state' : State} {n : Nat}
    {s s' : Workspace} (h : (state.principal context limits n).run.run s = (.ok state', s')) :
    (∃ sets, state' = { state with syzygies := sets }) ∧ s'.table = s.table := by
  obtain ⟨st, ws, h0, hs0, hst, hws, hsteps⟩ := principal_trace h
  have key : ∀ j ≤ state.generators,
      (∃ sets, st j = { state with syzygies := sets }) ∧ (ws j).table = s.table := by
    intro j
    induction j with
    | zero => intro _; exact ⟨⟨state.syzygies, by rw [hs0]⟩, h0.table⟩
    | succ j ih =>
      intro hj
      obtain ⟨⟨sets, hsets⟩, ht⟩ := ih (by omega)
      have hstep := hsteps j (by omega)
      unfold PrincipalStep at hstep
      split at hstep
      · obtain ⟨e1, e2⟩ := hstep
        rw [e1, e2]
        exact ⟨⟨sets, hsets⟩, ht⟩
      all_goals
        obtain ⟨w₁, q, hw, -, hadd⟩ := hstep
        obtain ⟨⟨sets', e⟩, ht'⟩ := addSyzygy_frame hadd
        exact ⟨⟨sets', by rw [e, hsets]⟩, by rw [ht', hw.table, ht]⟩
  have := key _ le_rfl
  rwa [hst, hws] at this


/-- `RankOk` reads the comparison only on `[0, n)`. -/
theorem rankOk_congr {cmp cmp' : Nat → Nat → Ordering} {n : Nat} {rank classes : Array Nat}
    (h : ∀ a < n, ∀ b < n, cmp' a b = cmp a b) (hr : RankOk cmp n rank classes) :
    RankOk cmp' n rank classes where
  size := hr.size
  perm := hr.perm
  sorted := hr.sorted.imp_of_mem fun {a b} ha hb hab => by
    rw [h a (hr.mem_lt ha) b (hr.mem_lt hb)]; exact hab
  lt a ha b hb := by rw [h a ha b hb]; exact hr.lt a ha b hb

/-- The state with element `g` and its label appended: what `State.ratio` reads
of the state `State.push` ranks. -/
def grown (state : State) (g : BasisElement) (index multiplier schreyer : Nat) : State :=
  { state with basis := state.basis.push g, labels := snoc state.labels index multiplier schreyer }

/-- On the old elements the grown state has the old ratios. -/
theorem ratio_grown {state : State} {g : BasisElement} {index multiplier schreyer n : Nat}
    (hn : state.basis.size = n) (hi : state.labels.index.size = 4 * n)
    (hm : state.labels.multiplier.size = 4 * n) (hs : state.labels.schreyer.size = 4 * n)
    (hix : index ≤ 4294967295) (hmul : multiplier ≤ 4294967295) (hsc : schreyer ≤ 4294967295)
    (table : MonomialTable) (order : TermOrder) {a b : Nat} (ha : a < n) (hb : b < n) :
    (grown state g index multiplier schreyer).ratio table order a b =
      state.ratio table order a b := by
  have sig : ∀ x < n, (snoc state.labels index multiplier schreyer).sig x = state.labels.sig x := by
    intro x hx
    obtain ⟨h1, -, h3⟩ := snoc_at hi hm hs hix hmul hsc (Nat.le_of_lt hx)
    simp only [Labels.sig, h1, h3, hx, ite_true]
  have lead : ∀ x < n, (state.basis.push g)[x]! = state.basis[x]! := by
    intro x hx
    rw [getElem!_pos _ x (by simp; omega), getElem!_pos _ x (by omega), Array.getElem_push_lt]
  simp only [State.ratio, State.leadingAt, grown, sig a ha, sig b hb, lead a ha, lead b hb]

/-- `State.push` with the ranking: from ranks valid for the `n` old elements and
a total preorder of the grown state's ratios on `n + 1` elements, the returned
state has ranks valid for all `n + 1`, the element, label, packed vectors and
member entry appended, and every other field unchanged. -/
theorem push_rank {context : Context} {limits : Limits} {state state' : State}
    {g : BasisElement} {index multiplier schreyer n : Nat} {s s' : Workspace}
    (hn : state.basis.size = n) (hi : state.labels.index.size = 4 * n)
    (hm : state.labels.multiplier.size = 4 * n) (hs : state.labels.schreyer.size = 4 * n)
    (hidx : index < state.members.size)
    (hr : RankOk (state.ratio s.table context.order) n state.rank state.classes)
    (hc : TotalPreorder ((grown state g index multiplier schreyer).ratio s.table context.order)
      (n + 1))
    (h : (state.push context limits g index multiplier schreyer).run.run s = (.ok state', s')) :
    n < limits.basis ∧ index ≤ 4294967295 ∧ multiplier ≤ 4294967295 ∧ schreyer ≤ 4294967295 ∧
      ∃ a b, PackOf s.table #[g.polynomial.monomial 0] a ∧ PackOf s.table #[schreyer] b ∧
        s'.table = s.table ∧
        RankOk ((grown state g index multiplier schreyer).ratio s.table context.order) (n + 1)
          state'.rank state'.classes ∧
        state' = { state with basis := state.basis.push g,
                              labels := snoc state.labels index multiplier schreyer,
                              leads := state.leads ++ a, sigs := state.sigs ++ b,
                              members := state.members.modify index (·.push n),
                              rank := state'.rank, classes := state'.classes } ∧
        state'.members.size = state.members.size ∧
        state'.members[index]! = state.members[index]!.push n ∧
        ∀ i ≠ index, state'.members[i]! = state.members[i]! := by
  obtain ⟨hb, h1, h2, h3, a, b, w, hA, hB, hw, hrun⟩ := push_spec h
  subst hn
  have hmid : (State.ratio w.table context.order
      { state with basis := state.basis.push g,
                   labels := snoc state.labels index multiplier schreyer,
                   leads := state.leads ++ a, sigs := state.sigs ++ b,
                   members := state.members.modify index (·.push state.basis.size) }) =
      (grown state g index multiplier schreyer).ratio w.table context.order := by
    funext x y
    simp only [State.ratio, State.leadingAt, grown]
  have hr' := rankOk_congr (cmp' := (grown state g index multiplier schreyer).ratio w.table
      context.order) (fun x hx y hy => by
        rw [hw]; exact ratio_grown rfl hi hm hs h1 h2 h3 _ _ hx hy) hr
  rw [← hw] at hc
  rw [← hmid] at hc hr'
  obtain ⟨hrank, heq, hwork⟩ := rankNewest_spec (by simp) hc hr' hrun
  rw [hmid, hw] at hrank
  refine ⟨hb, h1, h2, h3, a, b, hA, hB, by rw [hwork.table, hw], hrank, ?_⟩
  have hmem : state'.members = state.members.modify index (·.push state.basis.size) := by
    rw [heq]
  refine ⟨heq, by rw [hmem, Array.size_modify], ?_, fun i hi' => ?_⟩
  · rw [hmem, getElem!_pos _ index (by simpa using hidx), getElem!_pos _ index hidx,
      Array.getElem_modify_self]
  · rw [hmem]
    by_cases hlt : i < state.members.size
    · rw [getElem!_pos _ i (by simpa using hlt), getElem!_pos _ i hlt,
        Array.getElem_modify_of_ne (Ne.symm hi')]
    · rw [getElem!_neg _ i (by simpa using hlt), getElem!_neg _ i hlt]

/-- The index into which `State.principal` inserts the principal term of
generator `j`: that of element `n` for `lm(fⱼ)·sig`, else `j` for `lm(g)·eⱼ`. -/
def principalIndex (table : MonomialTable) (order : TermOrder) (state : State) (n j : Nat) :
    Nat :=
  if comparePrincipal table order state n j = .gt then state.labels.indexAt n else j

/-- The arena monomials whose product is the Schreyer monomial of that term. -/
def principalIds (table : MonomialTable) (order : TermOrder) (state : State) (n j : Nat) :
    Array Nat :=
  if comparePrincipal table order state n j = .gt then
    #[state.leading[j]!, state.labels.schreyerAt n]
  else #[state.leadingAt n, state.leading[j]!]

/-- The exponent vector of that Schreyer monomial. -/
def principalVec (table : MonomialTable) (order : TermOrder) (state : State) (n j : Nat) :
    Nat → Nat := fun v =>
  ((principalIds table order state n j).toList.map fun a => (table.exponent a v).toNat).sum

/-- A query vector decodes to the exponent sums. -/
theorem QueryOf.vec {table : MonomialTable} {ids : Array Nat} {q : ByteArray}
    (h : QueryOf table ids q) {v : Nat} (hv : v < table.arity) :
    queryVec q 0 v = (ids.toList.map fun a => (table.exponent a v).toNat).sum := by
  simp only [queryVec, Nat.zero_add]
  exact h.2 v hv

/-- A step that is not skipped inserts the principal vector into the principal index. -/
theorem PrincipalStep.insert {context : Context} {limits : Limits} {table : MonomialTable}
    {state st st' : State} {n j : Nat} {w w' : Workspace}
    (h : PrincipalStep context limits table state n j st st' w w')
    (hc : comparePrincipal table context.order state n j ≠ .eq) :
    ∃ w₁ q, WorkOnly w w₁ ∧ QueryOf table (principalIds table context.order state n j) q ∧
      (st.addSyzygy context limits (principalIndex table context.order state n j) q).run.run w₁ =
        (.ok st', w') := by
  unfold PrincipalStep at h
  unfold principalIds principalIndex
  revert h
  cases hc' : comparePrincipal table context.order state n j
  · intro h; simpa using h
  · exact absurd hc' hc
  · intro h; simpa using h

/-- The syzygy sets `sets` after the first `k` generator steps of
`State.principal` of element `n`: same number of sets, and each set is well
formed when the old one is, covers every old member of its index and every
principal vector inserted into it, and consists of old members and such
vectors. -/
def PrincipalSets (context : Context) (table : MonomialTable) (state : State) (n k : Nat)
    (sets : Array Syzygies) : Prop :=
  sets.size = state.syzygies.size ∧ ∀ i < state.syzygies.size,
    ∃ old new, state.syzygies[i]? = some old ∧ sets[i]? = some new ∧
      (old.valid context.variables = true → new.valid context.variables = true) ∧
      (∀ e < old.size, new.Covers context.variables (old.member context.variables e)) ∧
      (∀ j < k, comparePrincipal table context.order state n j ≠ .eq →
        principalIndex table context.order state n j = i →
        new.Covers context.variables (principalVec table context.order state n j)) ∧
      ∀ e < new.size,
        (∃ e' < old.size, ∀ v < context.variables,
          new.member context.variables e v = old.member context.variables e' v) ∨
        ∃ j < k, comparePrincipal table context.order state n j ≠ .eq ∧
          principalIndex table context.order state n j = i ∧
          ∀ v < context.variables,
            new.member context.variables e v = principalVec table context.order state n j v

private theorem sets_zero (context : Context) (table : MonomialTable) (state : State) (n : Nat) :
    PrincipalSets context table state n 0 state.syzygies := by
  refine ⟨rfl, fun i hi => ⟨state.syzygies[i], state.syzygies[i], by simp [hi], by simp [hi], id,
    fun e he => ⟨e, he, Divides.refl _ _⟩, fun j hj => absurd hj (Nat.not_lt_zero _),
    fun e he => .inl ⟨e, he, fun _ _ => rfl⟩⟩⟩

private theorem sets_step {context : Context} {limits : Limits} {table : MonomialTable}
    (htab : table.arity = context.variables) {state st st' : State} {n k : Nat}
    {w w' : Workspace} (hk : PrincipalSets context table state n k st.syzygies)
    (h : PrincipalStep context limits table state n k st st' w w') :
    PrincipalSets context table state n (k + 1) st'.syzygies := by
  obtain ⟨hsize, hk⟩ := hk
  by_cases hc : comparePrincipal table context.order state n k = .eq
  · have h' := h
    unfold PrincipalStep at h'
    rw [hc] at h'
    obtain ⟨rfl, -⟩ := h'
    refine ⟨hsize, fun i hi => ?_⟩
    obtain ⟨old, new, ho, hn, hval, hcov, hq, hmem⟩ := hk i hi
    refine ⟨old, new, ho, hn, hval, hcov, fun j hj hcj => ?_, fun e he => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hq j hj hcj
      · exact absurd hc hcj
    · rcases hmem e he with h | ⟨j, hj, h⟩
      · exact .inl h
      · exact .inr ⟨j, by omega, h⟩
  obtain ⟨w₁, q, -, hq, hadd⟩ := h.insert hc
  obtain ⟨-, set, set', inserted, work, hset, hvalid, hqs, hins, rfl⟩ := State.addSyzygy_spec hadd
  obtain ⟨hval', hcov', hcq, hmem', hfalse, -⟩ := Syzygies.insert_spec hvalid hins
  generalize hidx : principalIndex table context.order state n k = idx at hset ⊢
  have hlt : idx < st.syzygies.size := by
    by_contra hge
    rw [Array.getElem?_eq_none (by omega)] at hset
    cases hset
  -- In both cases the set of the principal index becomes `set'`.
  have hget : ∀ i, (if inserted then { st with syzygies := st.syzygies.set! idx set' }
      else st).syzygies[i]? = if i = idx then some set' else st.syzygies[i]? := by
    intro i
    cases inserted
    · rw [← hfalse rfl] at hset
      simp only [Bool.false_eq_true, ite_false]
      split
      · subst i; exact hset
      · rfl
    · simp only [ite_true, Array.set!, Array.getElem?_setIfInBounds]
      split
      · subst i; simp
      · rename_i hne; simp [Ne.symm hne]
  have hsz : (if inserted then { st with syzygies := st.syzygies.set! idx set' }
      else st).syzygies.size = st.syzygies.size := by
    cases inserted <;> simp [Array.set!]
  refine ⟨hsz.trans hsize, fun i hi => ?_⟩
  obtain ⟨old, new, ho, hn, hval, hcov, hqs', hmem⟩ := hk i hi
  rw [hget]
  by_cases hi' : i = idx
  · simp only [hi', ite_true]
    subst hi'
    rw [hset] at hn
    obtain rfl := Option.some.inj hn
    refine ⟨old, set', ho, rfl, fun _ => hval', fun e he => (hcov e he).mono hcov',
      fun j hj hcj hij => ?_, fun e he => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact (hqs' j hj hcj hij).mono hcov'
      · exact hcq.congr fun v hv => by
          rw [hq.vec (by rw [htab]; exact hv)]; rfl
    · rcases hmem' e he with ⟨e', he', heq⟩ | heq
      · rcases hmem e' he' with ⟨e'', he'', heq'⟩ | ⟨j, hj, hcj, hij, heq'⟩
        · exact .inl ⟨e'', he'', fun v hv => (heq v hv).trans (heq' v hv)⟩
        · exact .inr ⟨j, by omega, hcj, hij, fun v hv => (heq v hv).trans (heq' v hv)⟩
      · exact .inr ⟨k, by omega, hc, hidx, fun v hv => by
          rw [heq v hv, hq.vec (by rw [htab]; exact hv)]; rfl⟩
  · simp only [hi', ite_false]
    refine ⟨old, new, ho, hn, hval, hcov, fun j hj hcj hij => ?_, fun e he => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hqs' j hj hcj hij
      · exact absurd (hij.symm.trans hidx) hi'
    · rcases hmem e he with h | ⟨j, hj, h⟩
      · exact .inl h
      · exact .inr ⟨j, by omega, h⟩

/-- A successful `State.principal` of element `n` over a coherent-arity arena
leaves the syzygy sets in `PrincipalSets` for every generator: each final set
is well formed when the old one is, covers its old members and every principal
vector inserted into its index, and consists of old members and such
vectors. -/
theorem principal_sets {context : Context} {limits : Limits} {state state' : State} {n : Nat}
    {s s' : Workspace} (htab : s.table.arity = context.variables)
    (h : (state.principal context limits n).run.run s = (.ok state', s')) :
    PrincipalSets context s.table state n state.generators state'.syzygies := by
  obtain ⟨st, ws, -, hs0, hst, -, hsteps⟩ := principal_trace h
  have key : ∀ k ≤ state.generators, PrincipalSets context s.table state n k (st k).syzygies := by
    intro k
    induction k with
    | zero => intro _; rw [hs0]; exact sets_zero context s.table state n
    | succ k ih => intro hk; exact sets_step htab (ih (by omega)) (hsteps k (by omega))
  have := key _ le_rfl
  rwa [hst] at this

/-- A coordinate of a decoded arena monomial is its packed exponent. -/
theorem mono_apply (T : MonomialTable) (n id : Nat) (v : Fin n) :
    mono T n id v = (T.exponent id v).toNat := by
  simp [mono, HexMvPolyTheory.monoEquiv_apply, vec]

/-- The principal syzygies are genuine. For element `n` labelled by `s` with
polynomial `g` (stored label, leading monomial and generator leading monomial
denoting `s`, `lm g` and `lm fⱼ`), a step of `State.principal` that is not
skipped inserts, into `principalIndex`, the Schreyer monomial `principalVec` of
the larger of `lm(fⱼ)·s` and `lm(g)·eⱼ`, and that term is a syzygy signature. -/
theorem principal_syzygy {context : Context} {T : MonomialTable}
    (hT : Coherent T context.variables) {K : Type*} [Field K] {r : Nat}
    {f : Fin r → MvPolynomial (Fin context.variables) K} {state : State} {n : Nat}
    {s : HexGroebnerTheory.Signature.Term (order context) f}
    {g : MvPolynomial (Fin context.variables) K} {j : Fin r}
    (hrep : Represents T (state.labels.sig n) s)
    (hlead : mono T context.variables (state.leadingAt n) = (order context).degree g)
    (hgen : mono T context.variables state.leading[j.val]! = (order context).degree (f j))
    (hc : comparePrincipal T context.order state n j ≠ .eq)
    (hg : g ≠ 0) (hlab : HexGroebnerTheory.Signature.Labelled (order context) f s g)
    (hf : f j ≠ 0) :
    ∃ t : HexGroebnerTheory.Signature.Term (order context) f,
      t.index.val = principalIndex T context.order state n j ∧
      (∀ v : Fin context.variables,
        t.schreyer v = principalVec T context.order state n j v.val) ∧
      HexGroebnerTheory.Signature.Syzygy (order context) f t := by
  have heq := comparePrincipal_eq hT s g j hrep.1 hrep.2.symm hlead (f := f)
  unfold principalIndex principalVec principalIds
  cases hcp : comparePrincipal T context.order state n j
  · rw [hcp] at heq
    have hlt := compare_lt_iff_lt.mp heq.symm
    refine ⟨⟨j, (order context).degree g⟩, rfl, fun v => ?_,
      HexGroebnerTheory.Signature.Syzygy.principal_right hg hlab hf hlt⟩
    simp only [reduceCtorEq, ite_false, List.map, List.sum_cons, List.sum_nil, Nat.add_zero,
      HexGroebnerTheory.Signature.Term.schreyer, Finsupp.add_apply]
    rw [← hlead, ← hgen, mono_apply, mono_apply]
  · exact absurd hcp hc
  · rw [hcp] at heq
    have hgt := compare_gt_iff_gt.mp heq.symm
    refine ⟨HexGroebnerTheory.Signature.Term.shift ((order context).degree (f j)) s,
      by simp only [HexGroebnerTheory.Signature.Term.shift_index]; exact hrep.1, fun v => ?_,
      HexGroebnerTheory.Signature.Syzygy.principal_left hg hlab hf hgt⟩
    simp only [ite_true, List.map, List.sum_cons, List.sum_nil, Nat.add_zero,
      HexGroebnerTheory.Signature.Term.schreyer_shift, Finsupp.add_apply]
    rw [← hgen, hrep.2, mono_apply, mono_apply]
    rfl

/-- The parallel arrays of a labelled state of `k` elements agree in size with
its packed buffers, and the member lists of each index list exactly the
elements of that index. -/
structure Aligned (context : Context) (state : State) (k : Nat) : Prop where
  basis : state.basis.size = k
  index : state.labels.index.size = 4 * k
  multiplier : state.labels.multiplier.size = 4 * k
  schreyer : state.labels.schreyer.size = 4 * k
  leads : state.leads.size = 4 * context.variables * k
  sigs : state.sigs.size = 4 * context.variables * k
  members : ∀ i < state.members.size, ∀ p, p ∈ state.members[i]! ↔
    p < k ∧ state.labels.indexAt p = i

/-- `State.push` keeps `Aligned` for the grown state, appends the packed leading
and Schreyer rows of the new element, and keeps the old rows. -/
theorem push_aligned {context : Context} {limits : Limits} {state state' : State}
    {g : BasisElement} {index multiplier schreyer k : Nat} {s s' : Workspace}
    (ha : Aligned context state k) (htab : s.table.arity = context.variables)
    (hidx : index < state.members.size)
    (hr : RankOk (state.ratio s.table context.order) k state.rank state.classes)
    (hc : TotalPreorder ((grown state g index multiplier schreyer).ratio s.table context.order)
      (k + 1))
    (h : (state.push context limits g index multiplier schreyer).run.run s = (.ok state', s')) :
    Aligned context state' (k + 1) ∧
      (∀ v < context.variables,
        Native.read state'.leads 4 (4 * (context.variables * k + v)) =
          (s.table.exponent (g.polynomial.monomial 0) v).toNat ∧
        Native.read state'.sigs 4 (4 * (context.variables * k + v)) =
          (s.table.exponent schreyer v).toNat) ∧
      ∀ p < k, ∀ v < context.variables,
        Native.read state'.leads 4 (4 * (context.variables * p + v)) =
          Native.read state.leads 4 (4 * (context.variables * p + v)) ∧
        Native.read state'.sigs 4 (4 * (context.variables * p + v)) =
          Native.read state.sigs 4 (4 * (context.variables * p + v)) := by
  obtain ⟨-, h1, h2, h3, a, b, hA, hB, -, -, heq, hmsz, hmidx, hmother⟩ :=
    push_rank ha.basis ha.index ha.multiplier ha.schreyer hidx hr hc h
  have hbasis : state'.basis = state.basis.push g := by rw [heq]
  have hlabels : state'.labels = snoc state.labels index multiplier schreyer := by rw [heq]
  have hleads : state'.leads = state.leads ++ a := by rw [heq]
  have hsigs : state'.sigs = state.sigs ++ b := by rw [heq]
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  rw [htab] at hA1 hB1 hA2 hB2
  have off : ∀ p v, 4 * (context.variables * p + v) = 4 * context.variables * p + 4 * v := by
    intro p v; ring
  have hat : ∀ p ≤ k, (snoc state.labels index multiplier schreyer).indexAt p =
      if p < k then state.labels.indexAt p else index := fun p hp =>
    (snoc_at ha.index ha.multiplier ha.schreyer h1 h2 h3 hp).1
  have hold : ∀ p < k, (snoc state.labels index multiplier schreyer).indexAt p =
      state.labels.indexAt p := fun p hp => by
    rw [hat p hp.le]; simp only [hp, ite_true]
  have hnew : (snoc state.labels index multiplier schreyer).indexAt k = index := by
    rw [hat k le_rfl]; simp only [lt_irrefl, ite_false]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun v hv => ⟨?_, ?_⟩, fun p hp v hv => ⟨?_, ?_⟩⟩
  · rw [hbasis, Array.size_push, ha.basis]
  · rw [hlabels]; simp [snoc, ha.index, Width.bytes]; ring
  · rw [hlabels]; simp [snoc, ha.multiplier, Width.bytes]; ring
  · rw [hlabels]; simp [snoc, ha.schreyer, Width.bytes]; ring
  · rw [hleads, ByteArray.size_append, ha.leads, hA1]; ring
  · rw [hsigs, ByteArray.size_append, ha.sigs, hB1]; ring
  · intro i hi p
    rw [hmsz] at hi
    rw [hlabels]
    by_cases hix : i = index
    · subst hix
      rw [hmidx, Array.mem_push, ha.members i hi p]
      constructor
      · rintro (⟨hp, hpi⟩ | rfl)
        · exact ⟨by omega, by rw [hold p hp, hpi]⟩
        · exact ⟨by omega, hnew⟩
      · rintro ⟨hp, hpi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
        · rw [hold p hp] at hpi; exact .inl ⟨hp, hpi⟩
        · exact .inr rfl
    · rw [hmother i hix, ha.members i hi p]
      constructor
      · rintro ⟨hp, hpi⟩
        exact ⟨by omega, by rw [hold p hp, hpi]⟩
      · rintro ⟨hp, hpi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
        · rw [hold p hp] at hpi; exact ⟨hp, hpi⟩
        · rw [hnew] at hpi; exact absurd hpi.symm hix
  · rw [hleads, Buffer.read_append_right (by rw [ha.leads, off]; omega), ha.leads, off,
      Nat.add_sub_cancel_left, hA2 v hv]
    simp
  · rw [hsigs, Buffer.read_append_right (by rw [ha.sigs, off]; omega), ha.sigs, off,
      Nat.add_sub_cancel_left, hB2 v hv]
    simp
  · rw [hleads, Buffer.read_append_left (by rw [ha.leads, off]; exact slot_le hp hv)]
  · rw [hsigs, Buffer.read_append_left (by rw [ha.sigs, off]; exact slot_le hp hv)]

end HexGroebnerTheory.Refines.Signature

/-- info: 'HexGroebnerTheory.Signature.Syzygy.principal_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Signature.Syzygy.principal_left

/-- info: 'HexGroebnerTheory.Signature.Syzygy.principal_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Signature.Syzygy.principal_right

/-- info: 'HexGroebnerTheory.Refines.Signature.comparePrincipal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.comparePrincipal_eq

/-- info: 'HexGroebnerTheory.Refines.Signature.query_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.query_spec

/-- info: 'HexGroebnerTheory.Refines.Signature.pack_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.pack_spec

/-- info: 'HexGroebnerTheory.Refines.Signature.addSyzygy_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.addSyzygy_frame

/-- info: 'HexGroebnerTheory.Refines.Signature.principal_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.principal_trace

/-- info: 'HexGroebnerTheory.Refines.Signature.principal_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.principal_frame

/-- info: 'HexGroebnerTheory.Refines.Signature.snoc_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.snoc_at

/-- info: 'HexGroebnerTheory.Refines.Signature.push_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.push_spec

/-- info: 'HexGroebnerTheory.Refines.Signature.push_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.push_rank

/-- info: 'HexGroebnerTheory.Refines.Signature.principal_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.principal_sets

/-- info: 'HexGroebnerTheory.Refines.Signature.principal_syzygy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.principal_syzygy

/-- info: 'HexGroebnerTheory.Refines.Signature.push_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.push_aligned
