/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Signature.Inv
import all HexGroebner.Signature.Basic
import all HexGroebner.Signature.Pairs

@[expose] public section

/-! Growing the labelled basis (`PLAN-refines-signature.md` §2.4, C5, C6).

A round, and input normalization, push their new elements, then compute the
principal syzygies of each, then install the pairs of each. Each step keeps
`Valid`:

* `Valid.push`: appending an exactly labelled, canonical, nonzero element whose
  stored signature represents its label;
* `Valid.principal`: every inserted syzygy signature is genuine
  (`principal_syzygy`);
* `Valid.install`: every inserted syzygy signature is a Koszul syzygy signature
  (`koszul`), every old pending copy stays pending, and every regular pair
  `(n, i)`, `i < n`, has a J-pair signature that is a syzygy signature or
  pending.

`principal_loop` and `install_loop` iterate the last two over a list of
elements. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Signature Solve
open scoped Solve

variable {context : Context} {r : ℕ} {f : Fin r → Poly context}
  {lab : ℕ → Label (order context) f} {limits : Limits} {state state' : State} {s s' : Workspace}

/-! # The support scratch is untouched -/

section Support
open Hex.Groebner.Computation Queue

private theorem labels_support {labels labels' : Labels} {index multiplier schreyer : Nat}
    (h : (labels.push limits index multiplier schreyer).run.run s = (.ok labels', s')) :
    s'.support = s.support := by
  unfold Labels.push at h
  split at h
  · simp only [bind_ok, throw_ok, false_and, exists_false] at h
  · simp only [bind_ok, pure_ok] at h
    obtain ⟨_, t, ha, rfl, rfl⟩ := h
    exact (Normalize.allocate_ok ha).2

/-- `State.push` up to the ranking keeps the support scratch. -/
private theorem push_work {g : BasisElement} {index multiplier schreyer : Nat}
    (h : (state.push context limits g index multiplier schreyer).run.run s = (.ok state', s')) :
    ∃ a b w, w.table = s.table ∧ w.support = s.support ∧
      (State.rankNewest context limits
        { state with basis := state.basis.push g,
                     labels := snoc state.labels index multiplier schreyer,
                     leads := state.leads ++ a, sigs := state.sigs ++ b,
                     members := state.members.modify index (·.push state.basis.size) }).run.run
        w = (.ok state', s') := by
  unfold State.push at h
  simp only at h
  split at h
  · simp only [bind_ok, throw_ok, false_and, exists_false] at h
  · simp only [bind_ok, get_ok] at h
    obtain ⟨labels, t₁, hl, u, t₂, ⟨hu, hu'⟩, _, t₃, ha, a, t₄, hpa, b, t₅, hpb, _, t₆, hbump,
      h⟩ := h
    subst hu hu'
    obtain ⟨-, -, -, rfl, ht1⟩ := labels_push hl
    have hs1 := labels_support hl
    obtain ⟨rfl, -⟩ := pack_spec hpa
    obtain ⟨rfl, -⟩ := pack_spec hpb
    have ht3 := Normalize.allocate_ok ha
    simp only [State.bump, modify_ok] at hbump
    subst hbump
    exact ⟨a, b, _, by rw [← ht1, ← ht3.1], by rw [← hs1, ← ht3.2], h⟩

/-- `State.push` keeps the support scratch. -/
private theorem push_support {g : BasisElement} {index multiplier schreyer n : Nat}
    (hn : state.basis.size = n) (hi : state.labels.index.size = 4 * n)
    (hm : state.labels.multiplier.size = 4 * n) (hs : state.labels.schreyer.size = 4 * n)
    (hr : RankOk (state.ratio s.table context.order) n state.rank state.classes)
    (hc : TotalPreorder ((grown state g index multiplier schreyer).ratio s.table context.order)
      (n + 1))
    (h : (state.push context limits g index multiplier schreyer).run.run s = (.ok state', s')) :
    s'.support = s.support := by
  obtain ⟨-, h1, h2, h3, -⟩ := push_spec h
  obtain ⟨a, b, w, hw, hws, hrun⟩ := push_work h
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
  obtain ⟨-, -, hwork⟩ := rankNewest_spec (by simp) hc hr' hrun
  rw [hwork.support, hws]

/-- `State.addSyzygy` keeps the support scratch. -/
private theorem addSyzygy_support {index : Nat} {q : ByteArray}
    (h : (state.addSyzygy context limits index q).run.run s = (.ok state', s')) :
    s'.support = s.support := by
  unfold Hex.Groebner.Signature.State.addSyzygy at h
  rcases hs : state.syzygies[index]? with _ | set
  · rw [hs] at h
    simp only [throw_ok] at h
  · rw [hs] at h
    simp only at h
    split at h
    · simp only [bind_ok, throw_ok, false_and, exists_false] at h
    · split at h
      · rename_i set' inserted work hr
        obtain ⟨_, s₁, hsp, h⟩ := bind_ok.1 h
        obtain ⟨-, rfl⟩ := spend_ok.1 hsp
        cases inserted
        · simp only [Bool.not_false, ↓reduceIte, pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, s₂, ha, h⟩ := bind_ok.1 h
          obtain ⟨_, s₃, hb, h⟩ := bind_ok.1 h
          rw [pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [State.bump, modify_ok] at hb
          subst hb
          exact (Normalize.allocate_ok ha).2
      · simp only [throw_ok] at h

/-- `State.principal` keeps the support scratch. -/
private theorem principal_support {n : Nat}
    (h : (state.principal context limits n).run.run s = (.ok state', s')) :
    s'.support = s.support := by
  obtain ⟨st, ws, h0, -, -, hws, hsteps⟩ := principal_trace h
  have key : ∀ j ≤ state.generators, (ws j).support = s.support := by
    intro j
    induction j with
    | zero => intro _; exact h0.support
    | succ j ih =>
      intro hj
      have hstep := hsteps j (by omega)
      unfold PrincipalStep at hstep
      split at hstep
      · rw [hstep.2]; exact ih (by omega)
      all_goals
        obtain ⟨w₁, q, hw, -, hadd⟩ := hstep
        rw [addSyzygy_support hadd, hw.support, ih (by omega)]
  rw [← hws]
  exact key _ le_rfl

/-- `State.install` keeps the support scratch. -/
private theorem install_support {n : Nat}
    (h : (state.install context limits n).run.run s = (.ok state', s')) :
    s'.support = s.support := by
  unfold Hex.Groebner.Signature.State.install at h
  obtain ⟨_, s₁, hg, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := get_ok.1 hg
  by_cases hpairs : s.statistics.pairs + n > limits.pairs
  · simp only [hpairs, ↓reduceIte] at h
    obtain ⟨_, _, ht, -⟩ := bind_ok.1 h
    simp only [throw_ok] at ht
  simp only [hpairs, ↓reduceIte] at h
  obtain ⟨_, s₂, hs, h⟩ := bind_ok.1 h
  rw [set_ok] at hs
  subst hs
  generalize Hex.Groebner.Signature.State.native context limits = b at h
  generalize (if b = true then Hex.Groebner.Native.Signature.install context.variables n
      state.leads state.sigs state.labels.index state.rank state.syzygies
    else Hex.Groebner.Native.Signature.installCore context.variables n state.leads state.sigs
      state.labels.index state.rank state.syzygies) = plan at h
  by_cases hst : (plan.status != 1) = true
  · simp only [hst, ↓reduceIte] at h
    obtain ⟨_, _, ht, -⟩ := bind_ok.1 h
    simp only [throw_ok] at ht
  simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, s₃, hsp, h⟩ := bind_ok.1 h
  obtain ⟨_, s₄, hal, h⟩ := bind_ok.1 h
  obtain ⟨_, s₅, hb, h⟩ := bind_ok.1 h
  simp only [State.bump, modify_ok] at hb
  obtain ⟨_, s₆, hsp', h⟩ := bind_ok.1 h
  rw [pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨-, rfl⟩ := spend_ok.1 hsp
  obtain ⟨-, rfl⟩ := spend_ok.1 hsp'
  subst hb
  exact (Normalize.allocate_ok hal).2

end Support

/-- A regular pair `(a, b)` of the first `N` elements, `a` of larger ratio, has a
J-pair signature that is a syzygy signature or pending. -/
def Paired (T : MonomialTable) (f : Fin r → Poly context) (lab : ℕ → Label (order context) f)
    (pending : Std.TreeMap Nat Hex.Groebner.Signature.Pending) (a b : ℕ) : Prop :=
  Label.RatioLt (order context) f (lab b) (lab a) →
    Syzygy (order context) f (Label.jsig (order context) f (lab a) (lab b)) ∨
      InPending context T f pending (Label.jsig (order context) f (lab a) (lab b))

/-- `Valid` with the syzygy sets replaced by sound ones. -/
private theorem Valid.withSets {T : MonomialTable} (hv : Valid context T f lab state)
    {sets : Array Syzygies} (hsize : sets.size = r)
    (hsets : ∀ j < r, sets[j]!.valid context.variables = true ∧
      ∀ e < sets[j]!.size, ∃ t : Term (order context) f, t.index.val = j ∧
        (∀ v : Fin context.variables, t.schreyer v = sets[j]!.member context.variables e v) ∧
        Syzygy (order context) f t) :
    Valid context T f lab { state with syzygies := sets } where
  aligned := ⟨hv.aligned.1, hv.aligned.2, hv.aligned.3, hv.aligned.4, hv.aligned.5,
    hv.aligned.6, hv.aligned.7⟩
  leading := hv.leading
  members := hv.members
  genLead := hv.genLead
  genNonzero := hv.genNonzero
  canonical := hv.canonical
  poly := hv.poly
  exact := hv.exact
  sig := hv.sig
  packed := hv.packed
  rank := hv.rank
  syzygySize := hsize
  syzygy := hsets
  interned := hv.interned
  pending := hv.pending
  terms := hv.terms

/-- `Valid` with the pending signatures replaced by aligned ones. -/
private theorem Valid.withPending {T : MonomialTable} (hv : Valid context T f lab state)
    {pending : Std.TreeMap Nat Hex.Groebner.Signature.Pending}
    (hp : ∀ d, (pending.getD d {}).index.size % 4 = 0 ∧
      (pending.getD d {}).exps.size = 4 * context.variables * (pending.getD d {}).packed)
    (hi : ∀ d, ∀ a ∈ (pending.getD d {}).sigs, a.schreyer < T.count)
    (hb : ∀ d, (∀ k < (pending.getD d {}).packed, ∃ t : Term (order context) f,
        Native.read (pending.getD d {}).index 4 (4 * k) = t.index.val ∧
        ∀ v : Fin context.variables, vecAt context.variables (pending.getD d {}).exps k v =
          t.schreyer v) ∧
      ∀ a ∈ (pending.getD d {}).sigs, ∃ t : Term (order context) f, Represents T a t) :
    Valid context T f lab { state with pending } where
  aligned := ⟨hv.aligned.1, hv.aligned.2, hv.aligned.3, hv.aligned.4, hv.aligned.5,
    hv.aligned.6, hv.aligned.7⟩
  leading := hv.leading
  members := hv.members
  genLead := hv.genLead
  genNonzero := hv.genNonzero
  canonical := hv.canonical
  poly := hv.poly
  exact := hv.exact
  sig := hv.sig
  packed := hv.packed
  rank := hv.rank
  syzygySize := hv.syzygySize
  syzygy := hv.syzygy
  pending := hp
  interned := hi
  terms := hb

/-! # Appending pending entries to a class -/

section Add
open Hex.Groebner.Native Hex.Groebner.Native.Signature Buffer

/-- A pending class whose packed buffers are aligned. -/
private def AlignedClass (arity : Nat) (e : Hex.Groebner.Signature.Pending) : Prop :=
  e.index.size % 4 = 0 ∧ e.exps.size = 4 * arity * e.packed

/-- Appending entry `k` of an aligned plan keeps the class aligned, keeps its
packed copies and adds entry `k` as copy `e.packed`. -/
private theorem add_spec {arity : Nat} {plan : Install} {e : Hex.Groebner.Signature.Pending}
    {k : Nat} (hi : plan.pendingIndex.size % 4 = 0)
    (hx : plan.pendingExps.size = 4 * arity * (plan.pendingIndex.size / 4))
    (hk : k < plan.pendingIndex.size / 4) (he : AlignedClass arity e) :
    AlignedClass arity (Pending.add arity plan e k) ∧
      (Pending.add arity plan e k).packed = e.packed + 1 ∧
      (∀ p < e.packed, read (Pending.add arity plan e k).index 4 (4 * p) = read e.index 4 (4 * p) ∧
        ∀ v < arity, vecAt arity (Pending.add arity plan e k).exps p v = vecAt arity e.exps p v) ∧
      read (Pending.add arity plan e k).index 4 (4 * e.packed) = read plan.pendingIndex 4 (4 * k) ∧
      ∀ v < arity, vecAt arity (Pending.add arity plan e k).exps e.packed v =
        vecAt arity plan.pendingExps k v := by
  obtain ⟨he1, he2⟩ := he
  have hp : e.index.size = 4 * e.packed := by
    simp only [Hex.Groebner.Signature.Pending.packed]; omega
  have hsi : (plan.pendingIndex.extract (4 * k) (4 * k + 4)).size = 4 :=
    by rw [size_extract_of_le (by omega) (by omega)]; omega
  have hse : (plan.pendingExps.extract (4 * arity * k) (4 * arity * k + 4 * arity)).size =
      4 * arity := by
    have : 4 * arity * (k + 1) ≤ 4 * arity * (plan.pendingIndex.size / 4) :=
      Nat.mul_le_mul_left _ hk
    rw [size_extract_of_le (by rw [hx]; rw [Nat.mul_add] at this; omega) (by omega)]; omega
  have hsz : (Pending.add arity plan e k).index.size = e.index.size + 4 := by
    simp only [Pending.add, ByteArray.size_append, hsi]
  have hpk : (Pending.add arity plan e k).packed = e.packed + 1 := by
    simp only [Hex.Groebner.Signature.Pending.packed, hsz]; omega
  have off : ∀ p v, 4 * (arity * p + v) = 4 * arity * p + 4 * v := fun p v => by ring
  refine ⟨⟨by rw [hsz]; omega, ?_⟩, hpk, fun p hp' => ⟨?_, fun v hv => ?_⟩, ?_, fun v hv => ?_⟩
  · rw [hpk]
    simp only [Pending.add, ByteArray.size_append, hse, he2]; ring
  · simp only [Pending.add]
    rw [read_append_left (by omega)]
  · simp only [Pending.add, vecAt]
    rw [read_append_left (by rw [he2, off]; exact slot_le hp' hv)]
  · simp only [Pending.add]
    rw [read_append_right (by omega), show 4 * e.packed - e.index.size = 0 by omega,
      read_extract (by omega)]
    simp
  · simp only [Pending.add, vecAt]
    rw [read_append_right (by rw [he2, off]; omega),
      show 4 * (arity * e.packed + v) - e.exps.size = 4 * v by rw [he2, off]; omega,
      read_extract (by omega), off]

/-- Appending entries `ks` of an aligned plan keeps the class aligned, keeps its
packed copies and adds every entry of `ks` as a packed copy. -/
private theorem fold_spec {arity : Nat} {plan : Install} (hi : plan.pendingIndex.size % 4 = 0)
    (hx : plan.pendingExps.size = 4 * arity * (plan.pendingIndex.size / 4)) :
    ∀ (ks : List Nat), (∀ k ∈ ks, k < plan.pendingIndex.size / 4) →
      ∀ e : Hex.Groebner.Signature.Pending, AlignedClass arity e →
      AlignedClass arity (ks.foldl (Pending.add arity plan) e) ∧
        e.packed ≤ (ks.foldl (Pending.add arity plan) e).packed ∧
        (∀ p < e.packed, read (ks.foldl (Pending.add arity plan) e).index 4 (4 * p) =
            read e.index 4 (4 * p) ∧
          ∀ v < arity, vecAt arity (ks.foldl (Pending.add arity plan) e).exps p v =
            vecAt arity e.exps p v) ∧
        ∀ k ∈ ks, ∃ p < (ks.foldl (Pending.add arity plan) e).packed,
          read (ks.foldl (Pending.add arity plan) e).index 4 (4 * p) =
            read plan.pendingIndex 4 (4 * k) ∧
          ∀ v < arity, vecAt arity (ks.foldl (Pending.add arity plan) e).exps p v =
            vecAt arity plan.pendingExps k v := by
  intro ks
  induction ks with
  | nil => intro _ e he; exact ⟨he, le_rfl, fun p _ => ⟨rfl, fun _ _ => rfl⟩, by simp⟩
  | cons k ks ih =>
    intro hks e he
    obtain ⟨ha, hpk, hold, hrd, hvn⟩ := add_spec hi hx (hks k (by simp)) he
    obtain ⟨ha', hpk', hold', hnew'⟩ := ih (fun j hj => hks j (by simp [hj])) _ ha
    simp only [List.foldl_cons]
    refine ⟨ha', by omega, fun p hp => ⟨?_, fun v hv => ?_⟩, fun j hj => ?_⟩
    · rw [(hold' p (by omega)).1, (hold p hp).1]
    · rw [(hold' p (by omega)).2 v hv, (hold p hp).2 v hv]
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨e.packed, by omega, by rw [(hold' _ (by omega)).1, hrd],
          fun v hv => by rw [(hold' _ (by omega)).2 v hv, hvn v hv]⟩
      · exact hnew' j hj

/-- Appending entries of a plan whose packed copies satisfy `Q` to a class whose
packed copies satisfy `Q` keeps them satisfying `Q`; `Q` reads the index and
the exponents below the arity. -/
private theorem fold_copies {arity : Nat} {plan : Install} {Q : Nat → (Nat → Nat) → Prop}
    (hQ : ∀ i u u', (∀ v < arity, u v = u' v) → Q i u → Q i u')
    (hi : plan.pendingIndex.size % 4 = 0)
    (hx : plan.pendingExps.size = 4 * arity * (plan.pendingIndex.size / 4)) :
    ∀ (ks : List Nat), (∀ k ∈ ks, k < plan.pendingIndex.size / 4) →
      (∀ k ∈ ks, Q (read plan.pendingIndex 4 (4 * k)) (vecAt arity plan.pendingExps k)) →
      ∀ e : Hex.Groebner.Signature.Pending, AlignedClass arity e →
      (∀ p < e.packed, Q (read e.index 4 (4 * p)) (vecAt arity e.exps p)) →
      ∀ p < (ks.foldl (Pending.add arity plan) e).packed,
        Q (read (ks.foldl (Pending.add arity plan) e).index 4 (4 * p))
          (vecAt arity (ks.foldl (Pending.add arity plan) e).exps p) := by
  intro ks
  induction ks with
  | nil => intro _ _ e _ he; exact he
  | cons k ks ih =>
    intro hks hkr e he hb
    obtain ⟨ha, hpk, hold, hrd, hexp⟩ := add_spec hi hx (hks k (by simp)) he
    simp only [List.foldl_cons]
    refine ih (fun j hj => hks j (by simp [hj])) (fun j hj => hkr j (by simp [hj])) _ ha
      fun p hp => ?_
    rw [hpk] at hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
    · rw [(hold p hp).1]
      exact hQ _ _ _ (fun v hv => ((hold p hp).2 v hv).symm) (hb p hp)
    · rw [hrd]
      exact hQ _ _ _ (fun v hv => (hexp v hv).symm) (hkr k (by simp))

/-- Appending packed entries keeps the interned signatures. -/
private theorem foldl_add_sigs {arity : Nat} {plan : Install} (ks : List Nat)
    (e : Hex.Groebner.Signature.Pending) :
    (ks.foldl (Pending.add arity plan) e).sigs = e.sigs := by
  induction ks generalizing e with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons, ih]; rfl

end Add

/-- **Push.** Appending element `g` with stored signature `a` and label `lab n`,
`n` the old size, keeps `Valid` and the pending signatures, and leaves the
arena unchanged. -/
theorem Valid.push (hT : TableValid s.table context.variables)
    (hv : Valid context s.table f lab state) {g : BasisElement} {a : Sig} {t : ℕ}
    (hg : Canonical context s.table g.polynomial) (hg0 : 0 < g.polynomial.size)
    (hpoly : (lab state.basis.size).poly = denotePoly context s.table g.polynomial)
    (hexact : Labelled (order context) f (lab state.basis.size).sig (lab state.basis.size).poly)
    (hsc : a.schreyer < s.table.count) (hrep : Represents s.table a (lab state.basis.size).sig)
    (h : (state.push context limits g a.index t a.schreyer).run.run s = (.ok state', s')) :
    s'.table = s.table ∧ s'.support = s.support ∧ Valid context s'.table f lab state' ∧
      state'.basis = state.basis.push g ∧ state'.pending = state.pending ∧
      state'.leading = state.leading := by
  have hal := hv.aligned
  have hidx : a.index < state.members.size := by
    rw [hv.members, ← hrep.1]; exact (lab state.basis.size).sig.index.isLt
  obtain ⟨-, h1, h2, h3, -⟩ := push_spec h
  have hat : ∀ k ≤ state.basis.size,
      (snoc state.labels a.index t a.schreyer).sig k =
        if k < state.basis.size then state.labels.sig k else a := fun k hk => by
    obtain ⟨e1, -, e3⟩ := snoc_at hal.index hal.multiplier hal.schreyer h1 h2 h3 hk
    simp only [Labels.sig, e1, e3]
    split <;> rfl
  have hget : ∀ k ≤ state.basis.size, (state.basis.push g)[k]! =
      if k < state.basis.size then state.basis[k]! else g := fun k hk => by
    rw [getElem!_pos _ k (by simp; omega)]
    split
    · rename_i hlt; rw [getElem!_pos _ k hlt, Array.getElem_push_lt]
    · rename_i hlt; obtain rfl : k = state.basis.size := by omega
      simp
  have hnew : mono s.table context.variables (g.polynomial.monomial 0) =
      (order context).degree (lab state.basis.size).poly := by
    rw [hpoly, hg.degree hT.arity hg0]
  have hx : ∀ k : Fin (state.basis.size + 1),
      Represents s.table ((grown state g a.index t a.schreyer).labels.sig k) (lab k).sig ∧
        mono s.table context.variables ((grown state g a.index t a.schreyer).leadingAt k) =
          (order context).degree (lab k).poly := fun k => by
    simp only [grown, State.leadingAt]
    rw [hat k (by omega), hget k (by omega)]
    split
    · rename_i hk
      exact ⟨(hv.sig k hk).2, (hv.coherent_lead hT.coherent hk).2⟩
    · rename_i hk
      obtain ⟨k, hk'⟩ := k
      obtain rfl : k = state.basis.size := by simp at hk; omega
      exact ⟨hrep, hnew⟩
  have hc := ratio_preorder hT.coherent (fun k : Fin (state.basis.size + 1) => lab k) hx
  obtain ⟨-, -, -, -, A, B, -, -, hts, hrank, heq, hmsz, -, -⟩ :=
    push_rank rfl hal.index hal.multiplier hal.schreyer hidx hv.rank hc h
  obtain ⟨hal', hrd, hold⟩ := push_aligned hal hT.arity hidx hv.rank hc h
  have hsup := push_support rfl hal.index hal.multiplier hal.schreyer hv.rank hc h
  have hbasis : state'.basis = state.basis.push g := by rw [heq]
  have hlabels : state'.labels = snoc state.labels a.index t a.schreyer := by rw [heq]
  have hlead : state'.leading = state.leading := by rw [heq]
  have hsyz : state'.syzygies = state.syzygies := by rw [heq]
  have hpend : state'.pending = state.pending := by rw [heq]
  have hsz : state'.basis.size = state.basis.size + 1 := by rw [hbasis, Array.size_push]
  refine ⟨hts, hsup, ?_, hbasis, hpend, hlead⟩
  rw [hts]
  have hratio : state'.ratio s.table context.order =
      (grown state g a.index t a.schreyer).ratio s.table context.order := by
    funext x y
    simp only [State.ratio, State.leadingAt, grown, hbasis, hlabels]
  refine
    { aligned := hsz ▸ hal'
      leading := hlead ▸ hv.leading
      members := hmsz ▸ hv.members
      genNonzero := hv.genNonzero
      genLead := fun i => hlead ▸ hv.genLead i
      canonical := fun k hk => ?_
      poly := fun k hk => ?_
      exact := fun k hk => ?_
      sig := fun k hk => ?_
      packed := fun k hk v => ?_
      rank := hratio ▸ hsz ▸ hrank
      syzygySize := hsyz ▸ hv.syzygySize
      syzygy := hsyz ▸ hv.syzygy
      pending := hpend ▸ hv.pending
      interned := hpend ▸ hv.interned
      terms := hpend ▸ hv.terms }
  · rw [hsz] at hk
    rw [hbasis, hget k (by omega)]
    split
    · exact hv.canonical k (by assumption)
    · exact ⟨hg, hg0⟩
  · rw [hsz] at hk
    rw [hbasis, hget k (by omega)]
    split
    · exact hv.poly k (by assumption)
    · obtain rfl : k = state.basis.size := by omega
      exact hpoly
  · rw [hsz] at hk
    by_cases hk' : k < state.basis.size
    · exact hv.exact k hk'
    · obtain rfl : k = state.basis.size := by omega
      exact hexact
  · rw [hsz] at hk
    have e := hat k (by omega)
    obtain ⟨-, -, e3⟩ := snoc_at hal.index hal.multiplier hal.schreyer h1 h2 h3 (i := k) (by omega)
    rw [hlabels, e, e3]
    split
    · exact hv.sig k (by assumption)
    · obtain rfl : k = state.basis.size := by omega
      exact ⟨hsc, hrep⟩
  · rw [hsz] at hk
    simp only [vecAt]
    by_cases hk' : k < state.basis.size
    · rw [(hold k hk' v v.isLt).1, (hold k hk' v v.isLt).2]
      exact hv.packed k hk' v
    · obtain rfl : k = state.basis.size := by omega
      rw [(hrd v v.isLt).1, (hrd v v.isLt).2, ← mono_apply, ← mono_apply, hnew, hrep.2]
      exact ⟨rfl, rfl⟩

/-- **Principal syzygies.** `State.principal n` keeps `Valid`, and changes only
the syzygy sets. -/
theorem Valid.principal (hT : TableValid s.table context.variables)
    (hv : Valid context s.table f lab state) {n : ℕ} (hn : n < state.basis.size)
    (h : (state.principal context limits n).run.run s = (.ok state', s')) :
    s'.table = s.table ∧ s'.support = s.support ∧ Valid context s'.table f lab state' ∧
      state' = { state with syzygies := state'.syzygies } := by
  obtain ⟨⟨sets, rfl⟩, hts⟩ := principal_frame h
  have hsup := principal_support h
  obtain ⟨hsize, hsets⟩ := principal_sets hT.arity h
  refine ⟨hts, hsup, ?_, rfl⟩
  rw [hts]
  have hsz : state.syzygies.size = r := hv.syzygySize
  have hs' : sets.size = r := by rw [← hsz]; exact hsize
  refine hv.withSets hs' fun i hi => ?_
  obtain ⟨old, new, ho, hn', hval, -, -, hmem⟩ := hsets i (by omega)
  have eo : state.syzygies[i]! = old := by
    rw [getElem!_pos _ i (by omega)]; rw [Array.getElem?_eq_getElem (by omega)] at ho
    exact Option.some.inj ho
  have en : ({ state with syzygies := sets } : State).syzygies[i]! = new := by
    show sets[i]! = new
    rw [getElem!_pos _ i (by omega)]
    rw [Array.getElem?_eq_getElem (by omega)] at hn'
    exact Option.some.inj hn'
  rw [en]
  refine ⟨hval (eo ▸ (hv.syzygy i hi).1), fun e he => ?_⟩
  rcases hmem e he with ⟨e', he', heq⟩ | ⟨j, hj, hc, hij, heq⟩
  · obtain ⟨t, ht, hts', hsyz⟩ := (hv.syzygy i hi).2 e' (eo ▸ he')
    refine ⟨t, ht, fun v => ?_, hsyz⟩
    rw [hts' v, heq v v.isLt, eo]
  · have hjr : j < r := by have := hv.leading; simp [State.generators] at hj; omega
    obtain ⟨t, ht, hts', hsyz⟩ := principal_syzygy hT.coherent (j := ⟨j, hjr⟩)
      (hv.sig n hn).2 (hv.coherent_lead hT.coherent hn).2 (hv.genLead ⟨j, hjr⟩).2 hc
      (hv.poly_ne_zero hT.arity hn) (hv.exact n hn) (hv.genNonzero ⟨j, hjr⟩)
    refine ⟨t, ht.trans hij, fun v => ?_, hsyz⟩
    rw [hts' v, heq v v.isLt]

/-- **Pair installation.** `State.install n` keeps `Valid`, changes only the
syzygy sets and pending signatures, keeps every pending copy, and every pair
`(n, i)`, `i < n`, in either orientation, is installed. -/
theorem Valid.install (hT : TableValid s.table context.variables)
    (hv : Valid context s.table f lab state) {n : ℕ} (hn : n < state.basis.size)
    (h : (state.install context limits n).run.run s = (.ok state', s')) :
    s'.table = s.table ∧ s'.support = s.support ∧ Valid context s'.table f lab state' ∧
      state' = { state with syzygies := state'.syzygies, pending := state'.pending } ∧
      (∀ t, InPending context s.table f state.pending t →
        InPending context s.table f state'.pending t) ∧
      ∀ i < n, Paired s.table f lab state'.pending n i ∧
        Paired s.table f lab state'.pending i n := by
  open Hex.Groebner.Native.Signature in
  have hsup := install_support h
  obtain ⟨plan, hplan⟩ : ∃ plan, installCore context.variables n state.leads state.sigs
      state.labels.index state.rank state.syzygies = plan := ⟨_, rfl⟩
  have hpend := fun d => State.install_pending h hplan d
  obtain ⟨hst, hts, heq⟩ := State.install_spec h hplan
  have hI := installCore_spec hplan hst
  have hd := hv.denotes hn
  have hrank : ∀ a ≤ n, ∀ b ≤ n, state.rank[a]! < state.rank[b]! →
      Label.RatioLt (order context) f (lab a) (lab b) := fun a ha b hb hab =>
    (hv.rank_lt hT.coherent (by omega) (by omega)).1 hab
  have hexact : ∀ k ≤ n, (lab k).poly ≠ 0 ∧ Labelled (order context) f (lab k).sig (lab k).poly :=
    fun k hk => ⟨hv.poly_ne_zero hT.arity (by omega), hv.exact k (by omega)⟩
  have hsize : plan.sets.size = r := hI.size.trans hv.syzygySize
  have hsets : ∀ j < r, plan.sets[j]!.valid context.variables = true ∧
      ∀ e < plan.sets[j]!.size, ∃ t : Term (order context) f, t.index.val = j ∧
        (∀ v : Fin context.variables, t.schreyer v = plan.sets[j]!.member context.variables e v) ∧
        Syzygy (order context) f t := fun j hj => by
    have hjs : j < state.syzygies.size := hv.syzygySize ▸ hj
    refine ⟨hI.valid j (by rw [hI.size]; exact hjs), fun e he => ?_⟩
    rcases hI.new j hjs e he with ⟨m', hm', hme⟩ | ⟨i, hi, hr, hco, hix, hme⟩
    · obtain ⟨t, ht, hts', hsyz⟩ := (hv.syzygy j hj).2 m' hm'
      exact ⟨t, ht, fun v => by rw [hts' v, hme v v.isLt], hsyz⟩
    · obtain ⟨hx, hy⟩ := orientPair_le (rank := state.rank) hi
      have pe := pairSig_eq hd hx hy
      exact ⟨_, pe.2.symm.trans hix, fun v => (pe.1 v).symm.trans (hme v v.isLt).symm,
        koszul hd hrank hexact hi hr hco⟩
  have hQ : state'.pending = (List.range (plan.pendingIndex.size / 4)).foldl
      (enqueue context.variables plan) state.pending := by rw [heq]
  have hmem : ∀ d, ∀ k ∈ (List.range (plan.pendingIndex.size / 4)).filter
      (degree context.variables plan.pendingExps · = d), k < plan.pendingIndex.size / 4 :=
    fun d k hk => List.mem_range.mp (List.mem_filter.mp hk).1
  have fs := fun d => fold_spec hI.indexSize hI.expsSize _ (hmem d) _ (hv.pending d)
  have hv' : Valid context s.table f lab state' := by
    have hp : ∀ d, (state'.pending.getD d {}).index.size % 4 = 0 ∧
        (state'.pending.getD d {}).exps.size =
          4 * context.variables * (state'.pending.getD d {}).packed := fun d => by
      rw [(hpend d).1]; exact (fs d).1
    have hi : ∀ d, ∀ a ∈ (state'.pending.getD d {}).sigs, a.schreyer < s.table.count :=
      fun d a ha => by
        rw [(hpend d).1, foldl_add_sigs] at ha
        exact hv.interned d a ha
    have hplan : ∀ t < plan.pendingIndex.size / 4, ∃ u : Term (order context) f,
        Native.read plan.pendingIndex 4 (4 * t) = u.index.val ∧
        ∀ v : Fin context.variables, vecAt context.variables plan.pendingExps t v = u.schreyer v := by
      intro t ht
      obtain ⟨i, hi', -, -, hrd, hexp⟩ := hI.pending t ht
      obtain ⟨hx, hy⟩ := orientPair_le (rank := state.rank) hi'
      have pe := pairSig_eq hd hx hy
      exact ⟨_, hrd.trans pe.2, fun v => (hexp v v.isLt).trans (pe.1 v)⟩
    have hb : ∀ d, (∀ k < (state'.pending.getD d {}).packed, ∃ u : Term (order context) f,
        Native.read (state'.pending.getD d {}).index 4 (4 * k) = u.index.val ∧
        ∀ v : Fin context.variables, vecAt context.variables (state'.pending.getD d {}).exps k v =
          u.schreyer v) ∧
        ∀ a ∈ (state'.pending.getD d {}).sigs, ∃ u : Term (order context) f,
          Represents s.table a u := fun d => by
      rw [(hpend d).1]
      refine ⟨fold_copies (Q := fun i w => ∃ u : Term (order context) f, i = u.index.val ∧
          ∀ v : Fin context.variables, w v = u.schreyer v)
        (fun i w w' hw ⟨u, h1, h2⟩ => ⟨u, h1, fun v => (hw v v.isLt).symm.trans (h2 v)⟩)
        hI.indexSize hI.expsSize _ (hmem d) (fun k hk => hplan k (hmem d k hk)) _
        (hv.pending d) (hv.terms d).1, fun a ha => ?_⟩
      rw [foldl_add_sigs] at ha
      exact (hv.terms d).2 a ha
    rw [hQ] at hp hi hb
    rw [heq]
    exact (hv.withSets hsize hsets).withPending hp hi hb
  have hsyz : state'.syzygies = plan.sets := by rw [heq]
  have key : ∀ i < n, state.rank[i]! ≠ state.rank[n]! →
      Syzygy (order context) f (Label.jsig (order context) f (lab (orientPair state.rank i n).1)
        (lab (orientPair state.rank i n).2)) ∨
      InPending context s.table f state'.pending
        (Label.jsig (order context) f (lab (orientPair state.rank i n).1)
          (lab (orientPair state.rank i n).2)) := fun i hi hr => by
    obtain ⟨hx, hy⟩ := orientPair_le (rank := state.rank) hi
    have pe := pairSig_eq hd hx hy
    rcases hI.pairs i hi hr with hc | ⟨t, ht, hti, htv⟩
    · left
      refine hv'.syzygy_of_covers ?_
      rw [hsyz, show (Label.jsig (order context) f (lab (orientPair state.rank i n).1)
        (lab (orientPair state.rank i n).2)).index.val = _ from pe.2.symm]
      exact hc.congr fun v hv => by simp only [hv, dite_true]; exact (pe.1 ⟨v, hv⟩).symm
    · right
      refine ⟨degree context.variables plan.pendingExps t, ?_⟩
      rw [(hpend _).1]
      obtain ⟨p, hp, hpi, hpv⟩ := (fs (degree context.variables plan.pendingExps t)).2.2.2 t
        (List.mem_filter.mpr ⟨List.mem_range.mpr ht, by simp⟩)
      exact .inl ⟨p, hp, by rw [hpi, hti, pe.2],
        fun v => by rw [hpv v v.isLt, htv v v.isLt, pe.1 v]⟩
  refine ⟨hts, hsup, hts ▸ hv', by rw [heq], fun t ⟨d, hc⟩ => ⟨d, ?_⟩, fun i hi => ⟨?_, ?_⟩⟩
  · rw [(hpend d).1]
    obtain ⟨-, hle, hold, -⟩ := fs d
    rcases hc with ⟨k, hk, hki, hkv⟩ | ⟨a, ha, hlt, hrep⟩
    · exact .inl ⟨k, by omega, by rw [(hold k hk).1, hki],
        fun v => by rw [(hold k hk).2 v v.isLt, hkv v]⟩
    · exact .inr ⟨a, by rw [Pending.add_sigs]; exact ha, hlt, hrep⟩
  · intro hlt
    have hrk := (hv.rank_lt hT.coherent (by omega) hn).2 hlt
    have ho : orientPair state.rank i n = (n, i) := by
      unfold orientPair
      simp only [show ¬ state.rank[i]! > state.rank[n]! by omega, ↓reduceIte]
    have := key i hi (by omega)
    rw [ho] at this
    exact this
  · intro hlt
    have hrk := (hv.rank_lt hT.coherent hn (by omega)).2 hlt
    have ho : orientPair state.rank i n = (i, n) := by
      unfold orientPair
      simp only [show state.rank[i]! > state.rank[n]! by omega, ↓reduceIte]
    have := key i hi (by omega)
    rw [ho] at this
    exact this

/-- `State.principal` over a list of elements. -/
theorem principal_loop (hT : TableValid s.table context.variables)
    (hv : Valid context s.table f lab state) (l : List ℕ) (hl : ∀ n ∈ l, n < state.basis.size)
    (h : (forIn l state fun n st => do
        let st ← st.principal context limits n
        pure (ForInStep.yield st) : Hex.Groebner.Computation State).run.run s = (.ok state', s')) :
    s'.table = s.table ∧ s'.support = s.support ∧ Valid context s'.table f lab state' ∧
      state' = { state with syzygies := state'.syzygies } := by
  induction l generalizing state s with
  | nil =>
    simp only [List.forIn_nil] at h
    obtain ⟨rfl, rfl⟩ := Queue.pure_ok.1 h
    exact ⟨rfl, rfl, hv, rfl⟩
  | cons n l ih =>
    simp only [List.forIn_cons, bind_assoc, pure_bind] at h
    obtain ⟨st, w, h1, h2⟩ := Queue.bind_ok.1 h
    obtain ⟨t1, s1, v1, e1⟩ := hv.principal hT (hl n (by simp)) h1
    obtain ⟨t2, s2, v2, e2⟩ := ih (t1 ▸ hT) v1
      (fun m hm => by rw [e1]; exact hl m (by simp [hm])) h2
    refine ⟨t2.trans t1, s2.trans s1, v2, ?_⟩
    rw [e2, e1]

/-- `State.install` over a list of elements. -/
theorem install_loop (hT : TableValid s.table context.variables)
    (hv : Valid context s.table f lab state) (l : List ℕ) (hl : ∀ n ∈ l, n < state.basis.size)
    (h : (forIn l state fun n st => do
        let st ← st.install context limits n
        pure (ForInStep.yield st) : Hex.Groebner.Computation State).run.run s = (.ok state', s')) :
    s'.table = s.table ∧ s'.support = s.support ∧ Valid context s'.table f lab state' ∧
      state' = { state with syzygies := state'.syzygies, pending := state'.pending } ∧
      (∀ t, InPending context s.table f state.pending t →
        InPending context s.table f state'.pending t) ∧
      ∀ n ∈ l, ∀ i < n, Paired s.table f lab state'.pending n i ∧
        Paired s.table f lab state'.pending i n := by
  induction l generalizing state s with
  | nil =>
    simp only [List.forIn_nil] at h
    obtain ⟨rfl, rfl⟩ := Queue.pure_ok.1 h
    exact ⟨rfl, rfl, hv, rfl, fun _ h => h, by simp⟩
  | cons n l ih =>
    simp only [List.forIn_cons, bind_assoc, pure_bind] at h
    obtain ⟨st, w, h1, h2⟩ := Queue.bind_ok.1 h
    obtain ⟨t1, s1, v1, e1, p1, q1⟩ := hv.install hT (hl n (by simp)) h1
    obtain ⟨t2, s2, v2, e2, p2, q2⟩ := ih (t1 ▸ hT) v1
      (fun m hm => by rw [e1]; exact hl m (by simp [hm])) h2
    rw [t1] at p2 q2
    have keep : ∀ {a b : ℕ}, Paired s.table f lab st.pending a b →
        Paired s.table f lab state'.pending a b := fun hab hlt =>
      (hab hlt).imp id (p2 _)
    refine ⟨t2.trans t1, s2.trans s1, v2, by rw [e2, e1], fun t ht => p2 t (p1 t ht),
      fun m hm i hi => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨keep (q1 i hi).1, keep (q1 i hi).2⟩
    · exact q2 m hm i hi

end HexGroebnerTheory.Refines.Signature
