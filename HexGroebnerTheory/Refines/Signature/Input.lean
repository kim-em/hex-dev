/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Signature.Grow
public import HexGroebnerTheory.Refines.Driver.Input
import all HexGroebner.Signature.F4
import all HexGroebner.Runtime
import all HexGroebner.Signature.Basic
import all HexGroebnerTheory.Refines.Sort
import all HexGroebnerTheory.Refines.Driver.Input

@[expose] public section

/-! The labelled phase after input normalization (`PLAN-refines-signature.md`
§2.5, E2 and `Contract.input`).

When `Signature.F4.input` reaches `.rounds`, it has sorted the echelon form by
leading monomial into the indexed generators `fᵢ`, pushed each as the labelled
element `(eᵢ, fᵢ)`, computed their principal syzygies and installed their
pairs. `input_inv` shows that the result satisfies the labelled invariant
`Inv`: the generators span the input ideal, every element is exactly
labelled, and every regular pair of generators is a syzygy signature or
pending. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Signature Solve
open scoped Solve

variable {context : Context}

/-- `Computation.sort` returns `sortIds` and charges work only. -/
private theorem sort_holds {limits : Limits} {ids : Array Nat} {s : Workspace} :
    Holds ((Computation.sort context limits ids).run s)
      (fun a s' => a = Computation.sortIds s.table context.order ids ∧ Frame s s')
      (fun _ _ => True) := by
  unfold Computation.sort
  rw [Solve.holds_get_bind]
  exact holds_spend_bind _ _ _ _ (fun s' hf => ⟨rfl, hf⟩) (fun _ _ => trivial)

/-- The leading identifier of a basis element. -/
private abbrev key (x : BasisElement × Nat) : Nat := x.1.polynomial.monomial 0

private abbrev ins (m : Std.HashMap Nat Nat) (x : BasisElement × Nat) : Std.HashMap Nat Nat :=
  m.insert (key x) x.2

private theorem fold_miss (l : List (BasisElement × Nat)) (m : Std.HashMap Nat Nat) {k : Nat}
    (hk : k ∉ l.map key) : (l.foldl ins m)[k]? = m[k]? := by
  induction l generalizing m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    rw [List.foldl_cons, ih _ hk.2, Std.HashMap.getElem?_insert]
    simp [Ne.symm hk.1]

private theorem fold_hit (l : List (BasisElement × Nat)) (m : Std.HashMap Nat Nat)
    (hl : (l.map key).Nodup) {x : BasisElement × Nat} (hx : x ∈ l) :
    (l.foldl ins m)[key x]? = some x.2 := by
  induction l generalizing m with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons, List.nodup_cons] at hl
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [fold_miss _ _ hl.1, Std.HashMap.getElem?_insert_self]
    · exact ih _ hl.2 hx

/-- The position map of `input` sends each leading identifier of a basis with
distinct leading identifiers to its index. -/
private theorem positions_eq {T : MonomialTable} {echelon : Array BasisElement}
    (hB : Round.Basis context T echelon) {j : Nat} (hj : j < echelon.size) :
    (echelon.zipIdx.foldl (fun (m : Std.HashMap Nat Nat) x =>
      m.insert (x.1.polynomial.monomial 0) x.2) {})[echelon[j].polynomial.monomial 0]! = j := by
  have hkeys : echelon.zipIdx.toList.map key = echelon.toList.map (·.polynomial.monomial 0) := by
    rw [Array.toList_zipIdx]
    conv_rhs => rw [← List.zipIdx_map_fst 0 echelon.toList, List.map_map]
    rfl
  have hnd : (echelon.zipIdx.toList.map key).Nodup := by
    rw [hkeys, List.Nodup, List.pairwise_iff_getElem]
    intro a b ha hb hab he
    simp only [List.length_map, Array.length_toList] at ha hb
    have := hB.distinct a ha b hb (by
      simp only [List.getElem_map, Array.getElem_toList] at he
      simp only [Index.lead, getElem!_pos echelon a ha, getElem!_pos echelon b hb, he])
    omega
  have hmem : (echelon[j], j) ∈ echelon.zipIdx.toList := by
    rw [Array.mem_toList_iff, Array.mem_zipIdx_iff_getElem?]
    simp [hj]
  have := fold_hit _ {} hnd hmem
  rw [← Array.foldl_toList]
  exact (Std.HashMap.getElem!_eq_get!_getElem? ..).trans (by simp only [key] at this; rw [this]; rfl)

/-- The indexed generators of `input` are the echelon form reordered by the
reversed sorted leading identifiers: each is an echelon element with the
matching leading identifier, and every echelon element occurs. -/
private theorem gens_spec {T : MonomialTable} {echelon : Array BasisElement}
    (hT : Coherent T context.variables) (hB : Round.Basis context T echelon) :
    let L := (Computation.sortIds T context.order (echelon.map (·.polynomial.monomial 0))).reverse
    let G := L.map fun lead => echelon[(echelon.zipIdx.foldl (fun (m : Std.HashMap Nat Nat) x =>
      m.insert (x.1.polynomial.monomial 0) x.2) {})[lead]!]!
    L.size = echelon.size ∧
      (∀ i < L.size, ∃ j < echelon.size, G[i]! = echelon[j]! ∧
        L[i]! = echelon[j]!.polynomial.monomial 0) ∧
      ∀ j < echelon.size, ∃ i < L.size, G[i]! = echelon[j]! := by
  intro L G
  have hperm : L.toList.Perm (echelon.map (·.polynomial.monomial 0)).toList := by
    simp only [L, Array.toList_reverse]
    exact (List.reverse_perm _).trans (Refines.sortIds_perm hT _ _)
  have hsize : L.size = echelon.size := by
    have := hperm.length_eq
    simpa using this
  have hG : ∀ i < L.size, G[i]! = echelon[(echelon.zipIdx.foldl (fun (m : Std.HashMap Nat Nat) x =>
      m.insert (x.1.polynomial.monomial 0) x.2) {})[L[i]!]!]! := by
    intro i hi
    simp only [G, getElem!_pos (L.map _) i (by simpa using hi), Array.getElem_map,
      getElem!_pos L i hi]
  refine ⟨hsize, fun i hi => ?_, fun j hj => ?_⟩
  · have hmem : L[i] ∈ (echelon.map (·.polynomial.monomial 0)).toList :=
      hperm.mem_iff.mp (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
    rw [Array.toList_map, List.mem_map] at hmem
    obtain ⟨g, hg, he⟩ := hmem
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hg)
    refine ⟨j, hj, ?_, by rw [getElem!_pos L i hi, getElem!_pos echelon j hj]; exact he.symm⟩
    rw [hG i hi, getElem!_pos L i hi, ← he, positions_eq hB hj, getElem!_pos echelon j hj]
  · have hmem : echelon[j].polynomial.monomial 0 ∈ L.toList := by
      refine hperm.mem_iff.mpr ?_
      rw [Array.toList_map]
      exact List.mem_map_of_mem (Array.mem_toList_iff.mpr (Array.getElem_mem hj))
    obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hmem)
    refine ⟨i, hi, ?_⟩
    rw [hG i hi, getElem!_pos L i hi, he, positions_eq hB hj, getElem!_pos echelon j hj]

/-- The `.rounds` branch of `Signature.F4.input`, from the echelon form on. -/
private theorem build_holds {limits : Limits} {F : List (Poly context)} {echelon : Array BasisElement}
    {s : Workspace} (hT : TableValid s.table context.variables)
    (hS : Support.SupportValid s.support) (hB : Round.Basis context s.table echelon)
    (hI : Ideal.span {x | x ∈ denotes context s.table echelon} = Ideal.span {f | f ∈ F}) :
    Holds ((do
        let leads := (← Computation.sort context limits
          (echelon.map (·.polynomial.monomial 0))).reverse
        Computation.spend limits echelon.size
        let positions := echelon.zipIdx.foldl
          (fun (m : Std.HashMap Nat Nat) (g, i) => m.insert (g.polynomial.monomial 0) i) {}
        let generators := leads.map fun lead => echelon[positions[lead]!]!
        let one ← Computation.intern limits (Array.replicate context.variables 0)
        let m := generators.size
        let mut state : State := { leading := leads, members := Array.replicate m #[],
                                   syzygies := Array.replicate m {} }
        for i in [:m] do state ← state.push context limits generators[i]! i one leads[i]!
        for i in [:m] do state ← state.principal context limits i
        for i in [:m] do state ← state.install context limits i
        return ({ phase := .rounds, state, echelon } : Signature.Checkpoint) :
        Hex.Groebner.Computation Signature.Checkpoint).run s)
      (fun cp s' => cp.phase = .rounds → Inv context F s' cp) (fun _ _ => True) := by
  rw [holds_bind]
  refine holds_mono sort_holds (fun sorted s₁ hs₁ => ?_) (fun _ _ _ => trivial)
  obtain ⟨rfl, hf₁⟩ := hs₁
  refine holds_spend_bind _ _ _ _ (fun s₂ hf₂ => ?_) (fun _ _ => trivial)
  refine Refines.Round.holds_bind_ok fun one s₃ hone => ?_
  have hR := Table.run_intern (hf₂.1 ▸ hf₁.1 ▸ hT) limits
    (Array.replicate context.variables (0 : UInt64))
  change (Computation.intern limits _).run.run s₂ = _ at hone
  rw [hone] at hR
  obtain ⟨hT₃, hx₃, hS₃, -, -⟩ := hR
  rw [hf₂.1, hf₁.1] at hx₃
  rw [hf₂.2, hf₁.2] at hS₃
  obtain ⟨hsize, hgen, hall⟩ := gens_spec hT.coherent hB
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  generalize (Computation.sortIds s.table context.order
    (echelon.map (·.polynomial.monomial 0))).reverse = L at hsize hgen hall ⊢
  have hGL : (L.map fun lead => echelon[(echelon.zipIdx.foldl (fun (m : Std.HashMap Nat Nat) x =>
      m.insert (x.1.polynomial.monomial 0) x.2) {})[lead]!]!).size = L.size := Array.size_map ..
  generalize (L.map fun lead => echelon[(echelon.zipIdx.foldl (fun (m : Std.HashMap Nat Nat) x =>
      m.insert (x.1.polynomial.monomial 0) x.2) {})[lead]!]!) = G at hgen hall hGL ⊢
  dsimp only at hT₃ hx₃ hS₃
  have hB₃ := hB.extend hT.arity hx₃
  have hden : denotes context s₃.table echelon = denotes context s.table echelon :=
    Round.denotes_extend hT.arity hx₃ hB.canonical
  rcases Nat.eq_zero_or_pos G.size with hm | hm
  · have he : echelon = #[] := Array.eq_empty_of_size_eq_zero (by omega)
    rw [hm]
    simp only [List.range'_zero, List.forIn_nil, pure_bind]
    rw [holds_pure]
    intro _
    subst he
    refine ⟨hT₃, hS₃ ▸ hS, Cache.Valid.empty _ _, ⟨hT₃, hS₃ ▸ hS, hB₃, fun _ => hden ▸ hI⟩,
      .inr ⟨rfl, by simp, ?_⟩⟩
    rw [← hI]
    simp [denotes]
  -- The indexed generators, their labels, and the facts about each.
  let T := s₃.table
  let f : Fin G.size → Poly context := fun i => denotePoly context T G[i.val]!.polynomial
  let lab : ℕ → Label (order context) f := fun k =>
    if h : k < G.size then ⟨⟨⟨k, h⟩, 0⟩, f ⟨k, h⟩⟩ else ⟨⟨⟨0, hm⟩, 0⟩, 0⟩
  have hlab : ∀ k (h : k < G.size), lab k = ⟨⟨⟨k, h⟩, 0⟩, f ⟨k, h⟩⟩ := fun k h => by simp only [lab, h, dite_true]
  have hfact : ∀ k (hk : k < G.size), Canonical context T G[k]!.polynomial ∧ 0 < G[k]!.polynomial.size ∧
      L[k]! < T.count ∧ (order context).degree (f ⟨k, hk⟩) = mono T context.variables L[k]! := by
    intro k hk
    obtain ⟨j, hj, hGj, hLj⟩ := hgen k (by omega)
    have hmem : echelon[j]! ∈ echelon := by
      rw [getElem!_pos echelon j hj]; exact Array.getElem_mem hj
    have hc := hB₃.canonical _ hmem
    have hp := hB₃.nonzero _ hmem
    rw [hGj, hLj]
    refine ⟨hc, hp, hc.ids 0 hp, ?_⟩
    show (order context).degree (denotePoly context T G[k]!.polynomial) = _
    rw [hGj]
    exact hc.degree hT₃.arity hp
  let st₀ : State :=
    { leading := L, members := Array.replicate G.size #[], syzygies := Array.replicate G.size {} }
  have hv₀ : Valid context T f lab st₀ := {
    aligned := ⟨rfl, by simp [st₀], by simp [st₀], by simp [st₀], by simp [st₀], by simp [st₀], fun i hi p => by
      simp only [st₀, Array.size_replicate] at hi
      simp [st₀, getElem!_pos (Array.replicate G.size (#[] : Array Nat)) i (by simpa using hi)]⟩
    leading := by simp [st₀]; omega
    members := by simp [st₀]
    genNonzero i := by
      obtain ⟨hc, hp, -⟩ := hfact i i.isLt
      intro hz
      have := (hc.size_eq_zero hT₃.arity).mpr hz
      omega
    genLead i := ⟨(hfact i i.isLt).2.2.1, (hfact i i.isLt).2.2.2.symm⟩
    canonical k hk := by simp [st₀] at hk
    poly k hk := by simp [st₀] at hk
    exact k hk := by simp [st₀] at hk
    sig k hk := by simp [st₀] at hk
    packed k hk := by simp [st₀] at hk
    rank := ⟨by simp [st₀], by simp [st₀], by simp [st₀], fun a ha => by simp [st₀] at ha⟩
    syzygySize := by simp [st₀]
    syzygy j hj := by
      simp only [st₀, getElem!_pos (Array.replicate G.size ({} : Syzygies)) j (by simpa using hj),
        Array.getElem_replicate]
      exact ⟨by simp [Native.Signature.Syzygies.valid, Native.Signature.Syzygies.size], fun e he => by simp [Native.Signature.Syzygies.size] at he⟩
    pending d := by simp [st₀, Hex.Groebner.Signature.Pending.packed]
    interned d a ha := by simp [st₀] at ha
    terms d := ⟨fun k hk => by simp [st₀, Hex.Groebner.Signature.Pending.packed] at hk,
      fun a ha => by simp [st₀] at ha⟩ }
  -- Push the generators.
  rw [holds_bind]
  refine holds_mono (Q := fun (st : State) w => w.table = T ∧ w.support = s.support ∧
      Valid context T f lab st ∧ st.basis.size = G.size)
    (holds_forIn' _ _ _ (fun xs (st : State) w => ∃ k, xs = List.range' k (G.size - k) ∧
      k ≤ G.size ∧ w.table = T ∧ w.support = s.support ∧ Valid context T f lab st ∧
      st.basis.size = k) _ (fun _ _ => True) ?_ ?_ s₃
      ⟨0, rfl, Nat.zero_le _, rfl, hS₃, hv₀, rfl⟩) ?_ (fun _ _ _ => trivial)
  · rintro x xs st w ⟨k, hk, hkm, hw, hwS, hv, hb⟩
    have hlt : k < G.size := by
      rcases Nat.lt_or_ge k G.size with h | h
      · exact h
      · rw [Nat.sub_eq_zero_of_le h] at hk; simp at hk
    obtain ⟨rfl, rfl⟩ : x = k ∧ xs = List.range' (k + 1) (G.size - (k + 1)) := by
      rw [show G.size - k = (G.size - (k + 1)) + 1 by omega, List.range'_succ] at hk
      simp only [List.cons.injEq] at hk
      exact ⟨hk.1, hk.2⟩
    refine Refines.Round.holds_bind_ok fun st' w' hpush => ?_
    rw [holds_pure]
    obtain ⟨hc, hp, hsc, hdeg⟩ := hfact x hlt
    have hpush' : (st.push context limits G[x]! (⟨x, L[x]!⟩ : Sig).index one
        (⟨x, L[x]!⟩ : Sig).schreyer).run.run w = (.ok st', w') := hpush
    obtain ⟨ht', hs', hv', hb', -, -⟩ := Valid.push (hw ▸ hT₃) (by rw [hw]; exact hv)
      (by rw [hw]; exact hc) hp (by rw [hw, hb, hlab x hlt]) (by rw [hb, hlab x hlt]; exact labelled_single _)
      (by rw [hw]; exact hsc)
      (by
        rw [hw, hb, hlab x hlt]
        refine ⟨rfl, ?_⟩
        show (0 : Fin context.variables →₀ ℕ) + (order context).degree (f ⟨x, hlt⟩) = _
        rw [zero_add, hdeg])
      hpush'
    refine ⟨x + 1, rfl, hlt, ht'.trans hw, hs'.trans hwS, ?_, by rw [hb', Array.size_push, hb]⟩
    rw [ht', hw] at hv'
    exact hv'
  · rintro st w ⟨k, hk, hkm, hw, hwS, hv, hb⟩
    have : k = G.size := by
      rcases Nat.lt_or_ge k G.size with h | h
      · rw [show G.size - k = (G.size - (k + 1)) + 1 by omega, List.range'_succ] at hk; simp at hk
      · omega
    exact ⟨hw, hwS, hv, this ▸ hb⟩
  rintro st₁ w₁ ⟨hw₁, hwS₁, hv₁, hb₁⟩
  have hl : ∀ n ∈ List.range' 0 G.size, n < st₁.basis.size := fun n hn => by
    rw [List.mem_range'_1] at hn; omega
  refine Refines.Round.holds_bind_ok fun st₂ w₂ hpr => ?_
  obtain ⟨hw₂, hwS₂, hv₂, he₂⟩ := principal_loop (s := w₁) (by rw [hw₁]; exact hT₃) (by rw [hw₁]; exact hv₁) _ hl hpr
  have hb₂ : st₂.basis = st₁.basis := by rw [he₂]
  refine Refines.Round.holds_bind_ok fun st₃ w₃ hin => ?_
  obtain ⟨hw₃, hwS₃, hv₃, he₃, -, hpair⟩ := install_loop (s := w₂) (by rw [hw₂, hw₁]; exact hT₃) hv₂ _ (fun n hn => hb₂ ▸ hl n hn) hin
  have hb₃ : st₃.basis = st₁.basis := by rw [he₃]; exact hb₂
  have ht₃ : w₃.table = T := hw₃.trans (hw₂.trans hw₁)
  rw [holds_pure]
  intro _
  refine ⟨ht₃ ▸ hT₃, by rw [hwS₃, hwS₂, hwS₁]; exact hS, Cache.Valid.empty _ _,
    ⟨ht₃ ▸ hT₃, by rw [hwS₃, hwS₂, hwS₁]; exact hS, ht₃ ▸ hB₃, fun _ => by rw [ht₃, hden]; exact hI⟩,
    .inl ⟨G.size, f, lab, ?_, ?_, hv₃, ?_⟩⟩
  · rw [← hI, ← hden]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq, Round.mem_denotes]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj, hGj, -⟩ := hgen i (by omega)
      exact ⟨j, hj, by simp only [Round.den, f, T, hGj]⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, hi, hGi⟩ := hall j hj
      exact ⟨⟨i, by omega⟩, by simp only [Round.den, f, T, hGi]⟩
  · intro i
    refine ⟨by rw [hb₃, hb₁]; exact i.isLt, by rw [hlab i i.isLt], by rw [hlab i i.isLt]⟩
  · intro a ha b hb hr
    change a < st₃.basis.size at ha
    change b < st₃.basis.size at hb
    rw [hb₃, hb₁] at ha hb
    rw [hw₃]
    have hmem : ∀ n < G.size, n ∈ List.range' 0 G.size := fun n hn =>
      List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
    rcases Nat.lt_trichotomy a b with hab | rfl | hab
    · rcases (hpair b (hmem b hb) a hab).2 hr with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact absurd hr (Label.RatioLt.irrefl _)
    · rcases (hpair a (hmem a ha) b hab).1 hr with h | h
      · exact .inl h
      · exact .inr (.inl h)

private theorem rounds_inv {generators : Array RawPolynomial}
    (hraw : ∀ r ∈ generators, RawValid context r) {limits : Limits} {policy : Bool}
    {s s' : Workspace} {cp : Signature.Checkpoint}
    (hT : TableValid s.table context.variables) (hS : Support.SupportValid s.support)
    (h : (Signature.F4.input context limits generators policy).run s = (.ok cp, s'))
    (hr : cp.phase = .rounds) :
    Inv context (generators.toList.map (denoteRaw context)) s' cp := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp s' => cp.phase = .rounds →
    Inv context (generators.toList.map (denoteRaw context)) s' cp) ?_ h hr
  unfold Signature.F4.input
  apply Driver.echelon_holds _ hraw hT hS
  intro echelon s₃ hT₃ hS₃ hB hI
  rw [Solve.holds_get_bind]
  split
  · dsimp only
    split
    · rw [holds_bind, Solve.holds_throw]; trivial
    · intro h; cases h
  dsimp only
  split
  · rw [holds_bind]
    refine holds_mono Driver.direct_frame (fun r s₄ hf₄ => ?_) (fun _ _ _ => trivial)
    split
    · rw [holds_bind]
      refine Refines.Round.holds_modify (fun t => ⟨rfl, rfl⟩) (fun s₅ _ => ?_)
      rw [holds_pure]
      intro h; cases h
    · exact build_holds (hf₄.1 ▸ hT₃) (hf₄.2 ▸ hS₃) (hf₄.1 ▸ hB) (hf₄.1 ▸ hI)
  · exact build_holds hT₃ hS₃ hB hI

/-- **`Contract.input`.** A successful labelled input step that ends at
`.rounds` establishes the labelled invariant. -/
theorem input_inv {generators : Array RawPolynomial} (hraw : ∀ r ∈ generators, RawValid context r)
    {limits : Limits} {s s' : Workspace} {cp cp' : Signature.Checkpoint} (hp : cp.phase = .input)
    (hT : TableValid s.table context.variables) (hS : Support.SupportValid s.support)
    (h : (Signature.F4.step context limits generators cp).run s = (.ok cp', s'))
    (hr : cp'.phase = .rounds) :
    Inv context (generators.toList.map (denoteRaw context)) s' cp' := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun cp' s' => cp'.phase = .rounds →
    Inv context (generators.toList.map (denoteRaw context)) s' cp') ?_ h hr
  unfold Signature.F4.step
  refine holds_spend_bind _ _ _ _ (fun s₁ hf => ?_) (fun _ _ => trivial)
  rw [hp]
  simp only []
  refine Refines.Round.holds_bind_ok fun cp₁ s₂ hin => ?_
  rw [holds_pure]
  intro hr
  have h := rounds_inv hraw (hf.1 ▸ hT) (hf.2 ▸ hS) hin hr
  exact ⟨h.table, h.support, h.cache, h.handover, h.labelled⟩

end HexGroebnerTheory.Refines.Signature

/--
info: 'HexGroebnerTheory.Refines.Signature.input_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.input_inv
