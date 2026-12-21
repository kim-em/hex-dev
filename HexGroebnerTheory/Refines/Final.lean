/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Final.Basis
public import HexGroebnerTheory.Refines.Preprocess
public import HexGroebner.F4
import all HexGroebner.F4
import all HexGroebner.Polynomial
import all HexGroebner.Monomial
import all HexGroebner.Runtime

/-! Final interreduction and decoding of the F4 candidate.

`interreduce_spec`: from a valid arena, valid support scratch and a valid
reducer cache, and a basis of canonical nonzero polynomials whose denotations
form a Gröbner basis of an ideal `I`, a successful `F4.interreduce` returns a
basis whose denotations form a reduced Gröbner basis of `I`, canonical and
nonzero over an extension of the arena, with strictly decreasing leading
monomials (`Interreduced`). Both tail-reduction paths are covered: the batch
path (`limits.batchInterreduce`, one `SymbolicMatrix.reduce` of the nonzero
tails) and the per-tail path (`Polynomial.remainderWith`). Symbolic
preprocessing enters only through `Closure`, which `closure_holds` discharges
from `Preprocess.prepareWith_spec`. `step_interreduce` states the same
for `F4.step` at the `.interreduce` checkpoint.

`decode_spec`: the candidate built by `decode` lists the raw decodings of the
checkpoint basis, which denote it (`denoteRaw (toRaw ..) = denotePoly` by
definition) and are `RawValid`. `candidate_of_basis` turns `Interreduced` into
the three clauses of `CandidateSpec` for `I = Ideal.span F`.

`interreduce_spec` and `decode_spec` mention private executable definitions
and are reached with `import all`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Final
open Hex.Groebner Solve Rows

variable {context : Context}

@[expose] public section

/-- Symbolic preprocessing (`Preprocess.prepareWith_spec`) discharges the
closure finalization needs. -/
theorem closure_holds (context : Context) (limits : Limits) : Closure context limits := by
  intro T index basis targets cache s s' M hT hx hTs hS hidx hB htar hcache h
  have hP := Preprocess.prepareWith_spec hTs hS hcache hT.coherent hx hidx
    (fun g hg => (hB g hg).1) (fun r hr => by simp at hr) htar h
  have hA := hT.arity
  refine ⟨⟨hP.extend, hP.table, hP.valid, hP.targets, hP.mem_ideal, hP.closure fun g hg =>
    (hB g hg).1.extend hA (hx.trans hP.extend)⟩, hP.support⟩

/-- The postcondition of final interreduction from the arena `T`: the final
workspace extends `T` validly, and the output is a canonical nonzero reduced
Gröbner basis of `I` with strictly decreasing leading monomials. -/
structure Interreduced (context : Context) (T : MonomialTable) (s' : Workspace)
    (I : Ideal (MvPolynomial (Fin context.variables) (K context.field)))
    (out : Array BasisElement) : Prop where
  extend : Extends T s'.table
  table : TableValid s'.table context.variables
  support : Support.SupportValid s'.support
  canonical : ∀ g ∈ out, Canonical context s'.table g.polynomial ∧ 0 < g.polynomial.size
  groebner : IsGroebnerBasis (order context) {x | x ∈ denotes context s'.table out} I
  reduced : IsReduced (order context) {x | x ∈ denotes context s'.table out}
  sorted : ∀ i j : Fin out.size, i < j →
    (order context).toSyn ((order context).degree (denotePoly context s'.table out[j].polynomial)) <
      (order context).toSyn ((order context).degree (denotePoly context s'.table out[i].polynomial))

end

/-- The reduced tails handed to the reconstruction of final interreduction. -/
structure Reduction (context : Context) (T : MonomialTable) (minimal : Array BasisElement)
    (s : Workspace) (tails : Array BasisElement) : Prop where
  fresh : WorkspaceValid context T s
  size : tails.size = minimal.size
  rem : ∀ i (hi : i < tails.size), Remainder context s.table minimal
    (extractTail context.field (minimal[i]'(size ▸ hi)).polynomial) tails[i].polynomial

/-- Byte `m` of a packed read is the stored byte. -/
private theorem byte_read (w : Width) (d : ByteArray) (i : Nat) {m : Nat} (hm : m < w.bytes) :
    Bytes.byte (Packed.read w d i) m = d[i * w.bytes + m]! := by
  have hb : ∀ j : Nat, (d[j]! : UInt8).toNat < 2 ^ 8 := fun j => UInt8.toNat_lt _
  apply UInt8.toNat_inj.mp
  cases w <;> simp only [Width.bytes] at hm
  · obtain rfl : m = 0 := by omega
    simp [Packed.read, Bytes.byte, Width.bytes]
  · simp only [Packed.read, Width.bytes, Bytes.byte, UInt64.toNat_toUInt8, UInt64.toNat_or,
      UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64]
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat', UInt64.reduceToNat,
      Nat.reduceMod, Nat.reducePow] at *
    have h0 := hb (i * 2); have h1 := hb (i * 2 + 1)
    simp (disch := omega) only [Nat.mod_eq_of_lt]
    simp (disch := omega) only [Bytes.or_eq_add 8]
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · simp
    · simp; omega
  · simp only [Packed.read, Width.bytes, Bytes.byte, UInt64.toNat_toUInt8, UInt64.toNat_or,
      UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64]
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat', UInt64.reduceToNat,
      Nat.reduceMod, Nat.reducePow] at *
    have h0 := hb (i * 4); have h1 := hb (i * 4 + 1); have h2 := hb (i * 4 + 2)
    have h3 := hb (i * 4 + 3)
    simp (disch := omega) only [Nat.mod_eq_of_lt]
    simp (disch := omega) only [Bytes.or_eq_add 8]
    simp (disch := omega) only [Bytes.or_eq_add 16]
    simp (disch := omega) only [Bytes.or_eq_add 24]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> simp <;> omega

/-- Two buffers of `n` scalars with the same reads are equal. -/
private theorem eq_of_read (w : Width) {d d' : ByteArray} {n : Nat} (hd : d.size = w.bytes * n)
    (hd' : d'.size = w.bytes * n) (h : ∀ i < n, Packed.read w d i = Packed.read w d' i) : d = d' := by
  have hw := Bytes.bytes_pos w
  have key : ∀ j < w.bytes * n, d[j]! = d'[j]! := by
    intro j hj
    have hq : j / w.bytes < n := by
      rw [Nat.div_lt_iff_lt_mul hw]; rw [Nat.mul_comm] at hj; exact hj
    have e : j = j / w.bytes * w.bytes + j % w.bytes := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod j w.bytes).symm
    rw [e, ← byte_read w d _ (Nat.mod_lt _ hw), ← byte_read w d' _ (Nat.mod_lt _ hw), h _ hq]
  cases d; cases d'
  congr 1
  apply Array.ext (by simpa [ByteArray.size] using hd.trans hd'.symm)
  intro j h1 h2
  have := key j (by simp only [ByteArray.size] at hd; omega)
  rwa [getElem!_pos _ j (by simpa [ByteArray.size] using h1),
    getElem!_pos _ j (by simpa [ByteArray.size] using h2)] at this

/-- The polynomial `F4.interreduce` assembles from the leading term of `p` and
the packed terms of a canonical tail `r` is `prependLead`. -/
private theorem join_eq {T : MonomialTable} (hT : TableValid T context.variables)
    {p r : Hex.Groebner.Polynomial} (hp : Canonical context T p) (hp0 : 0 < p.size)
    (hr : Canonical context T r) (a b : Nat) :
    ({ support := Packed.push .u32 (.emptyWithCapacity a) (p.monomial 0).toUInt64 ++
          r.support.extract 0 (4 * r.size)
       coefficients := Packed.push context.field.width (.emptyWithCapacity b)
          (p.coefficient context.field 0) ++
          r.coefficients.extract 0 (context.field.width.bytes * r.size) } :
      Hex.Groebner.Polynomial) = prependLead context.field p r := by
  obtain ⟨hs, hsz, hm0, hc0, hj⟩ := prependLead_spec hT hp hp0 hr
  have h32 : ∀ id < T.count, id < 2 ^ 32 := fun id h => by have := hT.count; omega
  have hl := h32 _ (hp.ids 0 hp0)
  have hrs := hr.support
  have hrc := hr.coefficients
  have e0 : (ByteArray.emptyWithCapacity a).size = 0 := rfl
  have e0' : (ByteArray.emptyWithCapacity b).size = 0 := rfl
  generalize hq : prependLead context.field p r = q at hs hsz hm0 hc0 hj
  obtain ⟨qs, qc⟩ := q
  simp only [Hex.Groebner.Polynomial.mk.injEq]
  constructor
  · refine eq_of_read .u32 (n := r.size + 1) ?_ ?_ fun i hi => ?_
    · simp [ByteArray.size_append, ByteArray.size_extract, e0, Width.bytes, hrs]; omega
    · have := hs.support; rw [hsz] at this; simpa [Width.bytes] using this
    · have hp4 : (Packed.push .u32 (.emptyWithCapacity a) (p.monomial 0).toUInt64).size = 4 * 1 := by
        simp [e0, Width.bytes]
      rcases i with _ | k
      · rw [Bytes.read_append_left .u32 _ (by rw [hp4]; decide),
          Bytes.read_push_self .u32 (k := 0) (by rw [e0]; rfl) (by simp [Width.bytes]; omega)]
        apply UInt64.toNat_inj.mp
        have h0 : (Packed.read .u32 qs 0).toNat = p.monomial 0 := hm0
        rw [h0, Nat.toUInt64, UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.add_comm k 1, Bytes.read_append_right .u32 _ hp4 k]
        have := Bytes.read_extract_of_lt .u32 r.support (s := 0) (t := r.size) (i := k) (by omega)
        simp only [Width.bytes, Nat.zero_mul, Nat.zero_add] at this
        rw [Nat.mul_comm 4, this]
        have := (hj k (by omega)).1
        rw [Nat.add_comm 1 k]
        exact UInt64.toNat_inj.mp this.symm
  · refine eq_of_read context.field.width (n := r.size + 1) ?_ ?_ fun i hi => ?_
    · simp [ByteArray.size_append, ByteArray.size_extract, e0', hrc]; rw [Nat.mul_add]; omega
    · have := hs.coefficients; rw [hsz] at this; exact this
    · have hp4 : (Packed.push context.field.width (.emptyWithCapacity b)
          (p.coefficient context.field 0)).size = context.field.width.bytes * 1 := by
        simp [e0']
      rcases i with _ | k
      · rw [Bytes.read_append_left _ _ (by rw [hp4]; omega),
          Bytes.read_push_self _ (k := 0) (by rw [e0']; rfl) (residue_fits _ (hp.residue 0 hp0))]
        exact hc0.symm
      · rw [Nat.add_comm k 1, Bytes.read_append_right _ _ hp4 k]
        have := Bytes.read_extract_of_lt context.field.width r.coefficients (s := 0) (t := r.size)
          (i := k) (by omega)
        simp only [Nat.zero_mul, Nat.zero_add] at this
        rw [Nat.mul_comm, this]
        have := (hj k (by omega)).2
        rw [Nat.add_comm 1 k]
        exact this.symm

/-- **Final interreduction.** A successful `F4.interreduce` of a canonical
nonzero basis whose denotations form a Gröbner basis of `I` returns a reduced
Gröbner basis of `I` in strictly decreasing leading-monomial order, using the
symbolic preprocessing closure `closure_holds`. -/
private theorem interreduce_spec {limits : Limits}
    {B : Array BasisElement} {cache : ReducerCache} {s s' : Workspace}
    {I : Ideal (MvPolynomial (Fin context.variables) (K context.field))}
    (hT : TableValid s.table context.variables) (hS : Support.SupportValid s.support)
    (hcache : Cache.Valid s.table context.variables cache)
    (hB : ∀ g ∈ B, Canonical context s.table g.polynomial ∧ 0 < g.polynomial.size)
    (hG : IsGroebnerBasis (order context) {x | x ∈ denotes context s.table B} I)
    {out : Array BasisElement} (h : (F4.interreduce context limits B cache).run s = (.ok out, s')) :
    Interreduced context s.table s' I out := by
  have hC := closure_holds context limits
  have hTa := hT.arity
  have H : Holds ((F4.interreduce context limits B cache).run s)
      (fun out s' => Interreduced context s.table s' I out) (fun _ _ => True) := by
    unfold F4.interreduce
    rw [holds_bind]
    rcases hm : (Computation.minimal context limits B fun x => x.polynomial).run s with
      ⟨_ | minimal, s1⟩
    · trivial
    rw [holds_ok]
    have hL : Index.Leads s.table B := fun r hr => (hB _ (Array.getElem_mem hr.1)).1.ids 0 (by
      have := hr.2; rw [getElem!_pos B r hr.1] at this; omega) |> fun h => by
        simpa [Index.lead, getElem!_pos B r hr.1] using h
    have hz : ∀ r < B.size, Index.Nonzero B r := fun r hr => ⟨hr, by
      rw [getElem!_pos B r hr]; have := (hB _ (Array.getElem_mem hr)).2; omega⟩
    obtain ⟨hsub, hcover, hinc⟩ := Index.minimal_nonzero context limits B s s1 minimal
      hT.coherent hL hz hm
    have hc1 := Index.minimal_charges context limits B (·.polynomial) s
    rw [hm] at hc1
    have hf1 : Frame s s1 := ⟨hc1.table, hc1.support⟩
    rw [holds_bind]
    rcases hbuild : (ReducerIndex.build context limits minimal).run s1 with ⟨_ | index, s2⟩
    · trivial
    rw [holds_ok]
    have hc2 := Index.build_charges hbuild
    have hidx := Index.build_indexes hbuild
    have hf2 : Frame s s2 := Frame.trans ⟨hc2.table, hc2.support⟩ hf1
    rw [hf1.1] at hidx
    have hmin : ∀ g ∈ minimal, Canonical context s.table g.polynomial ∧ 0 < g.polynomial.size :=
      fun g hg => hB g (by simpa using hsub.subset (by simpa using hg))
    rw [holds_bind]
    refine holds_mono (holds_forIn_push minimal #[] _
      (fun g => (⟨extractTail context.field g.polynomial, g.sugar⟩ : BasisElement)) s2 (fun x acc s _ => ?_))
      (fun inputs s3 hin => ?_) (fun _ _ h => h)
    · dsimp only
      split
      · rename_i hgt
        refine holds_allocate_bind _ _ _ _ (fun s4 h4 => ?_) (fun _ _ _ _ => trivial)
        refine holds_spend_bind _ _ _ _ (fun s5 h5 => ?_) (fun _ _ => trivial)
        exact ⟨by simp only [extractTail, hgt, ↓reduceIte]; rfl, h5.trans h4⟩
      · rename_i hgt
        exact ⟨by simp only [extractTail, hgt, ↓reduceIte], Frame.refl _⟩
    · obtain ⟨hin, hf3⟩ := hin
      extract_lets inputs' empty w jp nz zero0
      have e3 : s3.table = s.table := hf3.1.trans hf2.1
      obtain rfl : inputs = minimal.map
          (fun g => (⟨extractTail context.field g.polynomial, g.sugar⟩ : BasisElement)) :=
        Array.ext' (by simpa using hin)
      have hinp : (minimal.map
          (fun g => (⟨extractTail context.field g.polynomial, g.sugar⟩ : BasisElement))).size = minimal.size ∧
          ∀ i (hi : i < (minimal.map
            (fun g => (⟨extractTail context.field g.polynomial, g.sugar⟩ : BasisElement))).size),
          (minimal.map (fun g => (⟨extractTail context.field g.polynomial, g.sugar⟩ : BasisElement)))[i] =
            ⟨extractTail context.field (minimal[i]'(by simpa using hi)).polynomial,
              (minimal[i]'(by simpa using hi)).sugar⟩ :=
        ⟨by simp, fun i hi => by simp⟩
      set inputs := minimal.map
        (fun g => (⟨extractTail context.field g.polynomial, g.sugar⟩ : BasisElement)) with hinputs
      have hcan : ∀ x ∈ inputs, Canonical context s.table x.polynomial := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
        rw [hinp.2 i hi]
        exact extractTail_canonical (hmin _ (Array.getElem_mem _)).1
      have hsetup : IndexedBasis context s.table index minimal := ⟨hT, hidx, hmin⟩
      have hfresh : WorkspaceValid context s.table s3 :=
        ⟨by rw [e3]; exact Extends.refl _, by rw [e3]; exact hT, by rw [hf3.2, hf2.2]; exact hS⟩
      have hjp : ∀ tails s4, Reduction context s.table minimal s4 tails →
          Holds ((jp tails).run s4) (fun out s' => Interreduced context s.table s' I out)
            (fun _ _ => True) := by
        intro tails s4 hR
        simp only [jp]
        rw [holds_bind]
        refine holds_mono (holds_range_push minimal.size _
          (fun i y => Built context s4.table minimal[i]! tails[i]!.polynomial y) s4
          (fun i hi acc s5 h5 => ?_)) (fun reduced s6 hred => ?_) (fun _ _ h => h)
        · have hfr := hR.fresh
          have hiT : i < tails.size := by rw [hR.size]; exact hi
          have hg := Array.getElem_mem hi
          have hgc : Canonical context s4.table minimal[i]!.polynomial := by
            rw [getElem!_pos minimal i hi]; exact (hmin _ hg).1.extend hTa hfr.extend
          have hg0 : 0 < minimal[i]!.polynomial.size := by
            rw [getElem!_pos minimal i hi]; exact (hmin _ hg).2
          have hrem : Remainder context s4.table minimal (extractTail context.field minimal[i]!.polynomial)
              tails[i]!.polynomial := by
            rw [getElem!_pos minimal i hi, getElem!_pos tails i hiT]; exact hR.rem i hiT
          refine holds_allocate_bind _ _ _ _ (fun s6 h6 => ?_) (fun _ _ _ _ => trivial)
          refine holds_spend_bind _ _ _ _ (fun s7 h7 => ?_) (fun _ _ => trivial)
          simp only [w]
          rw [join_eq hfr.table hgc hg0 hrem.canonical, holds_bind]
          rcases hmon : (Hex.Groebner.Polynomial.monic context limits
            (prependLead context.field minimal[i]!.polynomial tails[i]!.polynomial)).run s7 with ⟨_ | y, s8⟩
          · trivial
          rw [holds_ok, holds_pure]
          obtain ⟨hb, hf8⟩ := built_of_monic (sugar := minimal[i]!.sugar) hfr.table hgc hg0 hrem hmon
          exact ⟨_, hb, rfl, hf8.trans (h7.trans h6)⟩
        · obtain ⟨hf6, hrs, hbuilt⟩ := hred
          have hfr := hR.fresh
          have e6 : s6.table = s4.table := hf6.1
          rw [holds_bind]
          refine holds_of_ok (fun ids s7 hsort => ?_)
          refine holds_spend_bind _ _ _ _ (fun s8 h8 => ?_) (fun _ _ => trivial)
          rw [holds_pure]
          have e7 : s7.table = s6.table := by rw [sort_state hsort]
          have u7 : s7.support = s6.support := by rw [sort_state hsort]
          have e8 : s8.table = s4.table := h8.1.trans (e7.trans e6)
          have hT4 := hfr.table
          have hT4a := hT4.arity
          have hX := hfr.extend
          have hmin4 : ∀ g ∈ minimal, g.polynomial.monomial 0 < s.table.count := fun g hg =>
            (hmin g hg).1.ids 0 (hmin g hg).2
          have hlead : reduced.toList.map (fun g => g.polynomial.monomial 0) =
              minimal.toList.map (fun g => g.polynomial.monomial 0) := by
            apply List.ext_getElem (by simp [hrs])
            intro i h1 h2
            simp only [List.getElem_map, Array.getElem_toList]
            have hi : i < reduced.size := by simpa using h1
            have := (hbuilt i hi).lead
            rw [getElem!_pos minimal i (by omega)] at this
            exact this
          have hnd : (reduced.toList.map fun g => g.polynomial.monomial 0).Nodup := by
            rw [hlead]
            exact List.pairwise_map.mpr (hinc.imp fun {a b} hab he => hab.1 (by rw [he]))
          have hcoh6 : Coherent s6.table context.variables := by rw [e6]; exact hT4.coherent
          have hperm := sort_perm hcoh6 hsort
          obtain ⟨hsize, hfrom, hto⟩ := arrange (fun g : BasisElement => g.polynomial.monomial 0)
            reduced ids (fun (m : Std.HashMap Nat Nat) (x : BasisElement × Nat) =>
              m.insert (x.1.polynomial.monomial 0) x.2) (fun _ _ => rfl) hnd hperm
          generalize Array.map (fun id => reduced[(Array.foldl
            (fun (m : Std.HashMap Nat Nat) (x : BasisElement × Nat) =>
              m.insert (x.1.polynomial.monomial 0) x.2) ∅ reduced.zipIdx)[id]!]!) ids = o
            at hsize hfrom hto ⊢
          -- Members of the reduced basis.
          have hbuilt' : ∀ j (hj : j < reduced.size), Built context s4.table
              (minimal[j]'(hrs ▸ hj)) (tails[j]'(hR.size ▸ hrs ▸ hj)).polynomial reduced[j] := by
            intro j hj
            have := hbuilt j hj
            rwa [getElem!_pos minimal j (hrs ▸ hj), getElem!_pos tails j (hR.size ▸ hrs ▸ hj)] at this
          have hset : {x | x ∈ denotes context s4.table o} =
              {x | x ∈ denotes context s4.table reduced} := by
            ext q
            simp only [denotes, Set.mem_ofPred_eq, List.mem_map, Array.mem_toList_iff]
            constructor
            · rintro ⟨y, hy, rfl⟩
              obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hy
              obtain ⟨j, hj, he, -⟩ := hfrom k hk
              exact ⟨reduced[j], Array.getElem_mem hj, by rw [he]⟩
            · rintro ⟨y, hy, rfl⟩
              obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
              obtain ⟨k, hk, he⟩ := hto j hj
              exact ⟨o[k], Array.getElem_mem hk, by rw [he]⟩
          have hmono : ∀ g ∈ minimal, mono s4.table context.variables (g.polynomial.monomial 0) =
              mono s.table context.variables (g.polynomial.monomial 0) := fun g hg =>
            Preprocess.mono_ext hTa hX (hmin4 g hg)
          have hB4 : ∀ g ∈ B, Canonical context s4.table g.polynomial ∧ 0 < g.polynomial.size :=
            fun g hg => ⟨(hB g hg).1.extend hTa hX, (hB g hg).2⟩
          have hG4 : IsGroebnerBasis (order context) {x | x ∈ denotes context s4.table B} I := by
            rw [denotes_extend hTa hX (fun g hg => (hB g hg).1)]; exact hG
          have hsubB : ∀ g ∈ minimal, g ∈ B := fun g hg => by
            simpa using hsub.subset (by simpa using hg)
          obtain ⟨hgb, hrd⟩ := reduced_basis hT4 hB4 hG4 hsubB
            (fun g hg => by
              obtain ⟨m, hm, hle⟩ := hcover g hg
              refine ⟨m, hm, ?_⟩
              rw [hmono m hm, Preprocess.mono_ext hTa hX ((hB g hg).1.ids 0 (hB g hg).2)]
              exact hle)
            (hinc.imp_of_mem fun {a b} ha hb hab => by
              rw [hmono a (by simpa using ha), hmono b (by simpa using hb)]; exact hab)
            hR.size (fun i hi => hR.rem i hi) hrs hbuilt'
          have hcan : ∀ g ∈ o, Canonical context s4.table g.polynomial ∧ 0 < g.polynomial.size := by
            intro g hg
            obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hg
            obtain ⟨j, hj, he, -⟩ := hfrom k hk
            rw [he]
            exact ⟨(hbuilt' j hj).canonical, by rw [(hbuilt' j hj).size]; omega⟩
          refine ⟨by rw [e8]; exact hX, by rw [e8]; exact hT4,
            by rw [h8.2, u7, hf6.2]; exact hfr.support, by rw [e8]; exact hcan,
            by rw [e8, hset]; exact hgb, by rw [e8, hset]; exact hrd, fun i j hij => ?_⟩
          rw [e8]
          have hos : o.size = ids.size := by
            have := hperm.length_eq; simp at this; omega
          have hdeg : ∀ k (hk : k < o.size), (order context).degree
              (denotePoly context s4.table o[k].polynomial) =
              mono s6.table context.variables (ids[k]'(hos ▸ hk)) := by
            intro k hk
            obtain ⟨j, hj, he, hord⟩ := hfrom k hk
            rw [Array.getElem?_eq_getElem (hos ▸ hk)] at hord
            rw [(hcan _ (Array.getElem_mem hk)).1.degree hT4a (hcan _ (Array.getElem_mem hk)).2,
              Option.some.inj hord, he, e6]
          simp only [Fin.getElem_fin]
          rw [hdeg i i.isLt, hdeg j j.isLt]
          have hids : ∀ id ∈ (reduced.map fun g => g.polynomial.monomial 0).toList,
              id < s6.table.count := by
            intro id hid
            rw [Array.toList_map, hlead] at hid
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hid
            rw [e6]
            exact Nat.lt_of_lt_of_le (hmin4 g (by simpa using hg)) hX.count
          exact sort_decreasing hcoh6 hsort (nodup_vec hcoh6 hids (by rw [Array.toList_map]; exact hnd))
            hij (hos ▸ j.isLt)
      split
      · -- The batch path.
        refine holds_spend_bind _ _ _ _ (fun s4 h4 => ?_) (fun _ _ => trivial)
        have e4 : s4.table = s.table := h4.1.trans e3
        have hX4 : Extends s.table s4.table := by rw [e4]; exact Extends.refl _
        have hT4 : TableValid s4.table context.variables := by rw [e4]; exact hT
        have hS4 : Support.SupportValid s4.support := by rw [h4.2, hf3.2, hf2.2]; exact hS
        have hK4 : Cache.Valid s4.table context.variables cache := by rw [e4]; exact hcache
        split
        · -- Every tail is zero.
          rename_i hempty
          rw [holds_bind, holds_pure]
          refine hjp inputs s4 ⟨⟨hX4, hT4, hS4⟩, hinp.1, fun i hi => ?_⟩
          have hz : inputs[i].polynomial.size = 0 := by
            by_contra hne
            have : inputs[i] ∈ nz := Array.mem_filter.mpr ⟨Array.getElem_mem hi, by simpa using hne⟩
            rw [Array.isEmpty_iff.mp hempty] at this
            simp at this
          have := rem_self (basis := minimal) ((hcan _ (Array.getElem_mem hi)).extend hTa hX4) hz
          rw [hinp.2 i hi] at this ⊢
          exact this
        · rw [holds_bind]
          rcases hprep : (SymbolicMatrix.prepareWith context limits index minimal nz cache).run s4 with
            ⟨_ | M, s5⟩
          · trivial
          rw [holds_ok]
          have hnz : ∀ t ∈ nz, Canonical context s4.table t.polynomial := fun t ht => by
            rw [e4]; exact hcan t (Array.mem_filter.mp ht).1
          obtain ⟨hCl, hsup5⟩ := hC s.table index minimal nz cache s4 s5 M hT hX4 hT4 hS4 hidx hmin
            hnz hK4 hprep
          rw [e4] at hCl
          rw [holds_bind]
          rcases hred : (SymbolicMatrix.reduce context limits M).run s5 with ⟨_ | rs, s6⟩
          · trivial
          rw [holds_ok]
          obtain ⟨hf6, hR⟩ := reduce_spec hCl.valid hred
          rw [holds_bind]
          refine holds_mono (merge_loop rs inputs' _ (fun x c out s => ?_) s6)
            (fun r s7 hr => ?_) (fun _ _ h => h)
          · dsimp only
            refine holds_spend_bind _ _ _ _ (fun s8 h8 => ?_) (fun _ _ => trivial)
            split
            · rename_i hz
              exact ⟨by simp only [beq_iff_eq] at hz; simp [hz], h8⟩
            · rename_i hz
              exact ⟨by simp only [beq_iff_eq] at hz; simp [hz], h8⟩
          · obtain ⟨hf7, hsz, hget⟩ := hr
            rw [holds_bind, holds_pure]
            have e7 : s7.table = s5.table := hf7.1.trans hf6.1
            refine hjp _ s7 ⟨⟨by rw [e7]; exact hCl.extend, by rw [e7]; exact hCl.table,
              by rw [hf7.2, hf6.2]; exact hsup5⟩, hsz.trans hinp.1, fun i hi => ?_⟩
            have hi' : i < inputs.size := hsz ▸ hi
            have := batch_rem hCl hR hTa hcan hi' (out := r.2[i])
              (by rw [← getElem!_pos r.2 i hi]; exact hget i hi')
            rw [hinp.2 i hi'] at this
            rw [e7]
            exact this
      · -- The per-tail path.
        rw [holds_bind]
        refine holds_mono (remainders_rem hC hsetup inputs hcan hfresh)
          (fun tails s4 hh => hjp tails s4 ⟨hh.2.1, ?_, fun i hi => ?_⟩) (fun _ _ h => h)
        · have hl := hh.2.2.length_eq
          simp only [Array.length_toList] at hl
          rw [← hl]; exact hinp.1
        · have hi' : i < inputs.size := by
            have hl := hh.2.2.length_eq
            simp only [Array.length_toList] at hl
            omega
          have := forall₂_getElem hh.2.2 (i := i) (by simpa using hi') (by simpa using hi)
          simp only [Array.getElem_toList] at this
          rw [hinp.2 i hi'] at this
          exact this
  exact H.ok h


/-- `F4.step` at the `.interreduce` checkpoint: on success the checkpoint is
`.complete`, keeps its queue, releases its cache, and its basis is the reduced
Gröbner basis of `Interreduced`. -/
public theorem step_interreduce {limits : Limits}
    {raw : Array RawPolynomial} {cp cp' : F4.Checkpoint} {s s' : Workspace}
    {I : Ideal (MvPolynomial (Fin context.variables) (K context.field))}
    (hphase : cp.phase = .interreduce)
    (hT : TableValid s.table context.variables) (hS : Support.SupportValid s.support)
    (hcache : Cache.Valid s.table context.variables cp.cache)
    (hB : ∀ g ∈ cp.basis, Canonical context s.table g.polynomial ∧ 0 < g.polynomial.size)
    (hG : IsGroebnerBasis (order context) {x | x ∈ denotes context s.table cp.basis} I)
    (h : (F4.step context limits raw cp).run s = (.ok cp', s')) :
    cp' = { cp with basis := cp'.basis, phase := .complete, cache := .empty } ∧
      Interreduced context s.table s' I cp'.basis := by
  have H : Holds ((F4.step context limits raw cp).run s)
      (fun cp' s' => cp' = { cp with basis := cp'.basis, phase := .complete, cache := .empty } ∧
        Interreduced context s.table s' I cp'.basis) (fun _ _ => True) := by
    unfold F4.step
    refine holds_spend_bind _ _ _ _ (fun s1 h1 => ?_) (fun _ _ => trivial)
    rw [hphase]
    simp only []
    rw [holds_bind]
    refine holds_of_ok (fun basis s2 hrun => ?_)
    rw [holds_pure]
    have hT1 : TableValid s1.table context.variables := by rw [h1.1]; exact hT
    have r := interreduce_spec hT1 (by rw [h1.2]; exact hS) (by rw [h1.1]; exact hcache.trim)
      (by rw [h1.1]; exact hB) (by rw [h1.1]; exact hG) hrun
    rw [h1.1] at r
    exact ⟨rfl, r⟩
  exact H.ok h

/-- A decoding cache of `F4.decodeBasis`: every filled entry is the decoded
exponent vector of its monomial. -/
private def Cached (T : MonomialTable) (d : Array (Option (Array Nat))) : Prop :=
  ∀ id e, d[id]? = some (some e) → e = T.exponentsAt id

/-- `decodeBasis` decodes every basis member over the workspace arena, in
order, and leaves the arena unchanged. -/
private theorem decodeBasis_spec {limits : Limits} {basis : Array BasisElement}
    {s s' : Workspace} {out : Array RawPolynomial}
    (h : (F4.decodeBasis context limits basis).run s = (.ok out, s')) :
    out.toList = basis.toList.map (fun g => g.polynomial.toRaw context.field s.table) ∧
      s'.table = s.table := by
  have H : Holds ((F4.decodeBasis context limits basis).run s)
      (fun out s' => out.toList = basis.toList.map
        (fun g => g.polynomial.toRaw context.field s.table) ∧ s'.table = s.table)
      (fun _ _ => True) := by
    unfold F4.decodeBasis
    rw [holds_get_bind]
    dsimp only
    rw [holds_bind, ← Array.forIn_toList]
    refine holds_forIn' basis.toList _ _
      (fun l b s' => ∃ pre, basis.toList = pre ++ l ∧
        b.2.toList = pre.map (fun g => g.polynomial.toRaw context.field s.table) ∧
        Cached s.table b.1 ∧ s'.table = s.table) _ _ ?_ ?_ s
      ⟨[], by simp, by simp, fun id e he => ?_, rfl⟩
    · rintro x l ⟨c, acc⟩ s1 ⟨pre, hxs, hacc, hc, hs1⟩
      dsimp only at hacc hc
      refine holds_spend_bind _ _ _ _ (fun s2 h2 => ?_) (fun _ _ => trivial)
      refine holds_allocate_bind _ _ _ _ (fun s3 h3 => ?_) (fun _ _ _ _ => trivial)
      rw [holds_bind]
      refine holds_mono (Q := fun b s' => Cached s.table b.1 ∧
        b.2 = x.polynomial.toRaw context.field s.table ∧ s' = s3) ?_ ?_ (fun _ _ h => h)
      · generalize x.polynomial = p
        generalize s.table = T at hc ⊢
        rw [Std.Legacy.Range.forIn_eq_forIn_range']
        simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
        have hlen : (p.toRaw context.field T).toList.length = p.size := by simp [Polynomial.toRaw]
        refine holds_forIn' (List.range' 0 p.size) _ _
          (fun l b s' => s' = s3 ∧ Cached T b.1 ∧ l = List.range' b.2.size (p.size - b.2.size) ∧
            b.2.size ≤ p.size ∧ b.2.toList = (p.toRaw context.field T).toList.take b.2.size) _ _ ?_ ?_ s3
          ⟨rfl, hc, by simp, by simp, by simp⟩
        · rintro y l ⟨c, r⟩ s1 ⟨rfl, hc, hl, hle, hr⟩
          dsimp only at hc hl hle hr ⊢
          have hlt : r.size < p.size := by
            rcases Nat.lt_or_ge r.size p.size with h | h
            · exact h
            · simp [show p.size - r.size = 0 by omega] at hl
          rw [show p.size - r.size = (p.size - r.size - 1) + 1 by omega, List.range'_succ] at hl
          obtain ⟨rfl, rfl⟩ := List.cons.inj hl
          have hpush : ∀ e, e = T.exponentsAt (p.monomial r.size) →
              (r.push ⟨e, p.coefficient context.field r.size⟩).toList =
                (p.toRaw context.field T).toList.take (r.push ⟨e, p.coefficient context.field r.size⟩).size := by
            rintro e rfl
            rw [Array.toList_push, Array.size_push, List.take_add_one, hr,
              List.getElem?_eq_getElem (by rw [hlen]; exact hlt)]
            simp [Polynomial.toRaw]
          have hrest : ∀ e, List.range' (r.size + 1) (p.size - r.size - 1) =
              List.range' (r.push ⟨e, p.coefficient context.field r.size⟩).size
                (p.size - (r.push ⟨e, p.coefficient context.field r.size⟩).size) := fun e => by
            simp only [Array.size_push]; congr 1
          split
          · rename_i e he
            simp only [pure_bind, holds_pure]
            have := hc _ _ he
            exact ⟨by trivial, hc, hrest e, by simp; omega, hpush e this⟩
          · simp only [pure_bind, holds_pure]
            refine ⟨by trivial, fun id e he => ?_, hrest _, by simp; omega, hpush _ rfl⟩
            simp only [Array.set!, Array.getElem?_setIfInBounds] at he
            split at he
            · rename_i h1
              split at he
              · simp only [Option.some.injEq] at he; rw [← he, h1]
              · simp at he
            · exact hc id e he
          · simp only [pure_bind, holds_pure]
            exact ⟨by trivial, hc, hrest _, by simp; omega, hpush _ rfl⟩
        · rintro ⟨c, r⟩ s1 ⟨rfl, hc, hl, hle, hr⟩
          dsimp only at hc hl hle hr ⊢
          have hsz : r.size = p.size := by
            rcases Nat.lt_or_ge r.size p.size with h | h
            · simp [List.range'_eq_nil_iff] at hl; omega
            · omega
          refine ⟨hc, ?_, rfl⟩
          apply Array.toList_inj.mp
          rw [hr, hsz, ← hlen, List.take_length]
      · rintro ⟨c', r⟩ s4 ⟨hc', rfl, rfl⟩
        rw [holds_pure]
        exact ⟨pre ++ [x], by simp [hxs], by simp [hacc], hc', by rw [h3.1, h2.1, hs1]⟩
    · rintro ⟨c, acc⟩ s1 ⟨pre, hxs, hacc, -, hs1⟩
      rw [holds_pure]
      simp only [List.append_nil] at hxs
      exact ⟨by rw [hacc, hxs], hs1⟩
    · simp only [Array.getElem?_replicate] at he
      split at he <;> simp at he
  exact H.ok h

/-- The raw decoding of a canonical polynomial is valid raw input. -/
theorem rawValid_toRaw {T : MonomialTable} (hT : T.arity = context.variables)
    {p : Hex.Groebner.Polynomial} (hp : Canonical context T p) :
    RawValid context (p.toRaw context.field T) := by
  intro t ht
  simp only [Hex.Groebner.Polynomial.toRaw, Array.mem_map, Array.mem_range] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  exact ⟨by simp [MonomialTable.exponentsAt, hT], hp.residue i hi⟩

/-- `decode` produces the candidate whose polynomials are the raw decodings of
the checkpoint basis over the workspace arena; they denote the packed basis and
are valid raw input when the basis is canonical. -/
private theorem decode_spec {state : ResumeState} {limits : Limits} {s s' : Workspace}
    {c : Candidate} (h : (decode state limits).run s = (.ok c, s')) :
    c.context = state.context ∧
      c.polynomials.toList.map (denoteRaw state.context) =
        denotes state.context s.table state.checkpoint.basis ∧
      ((∀ g ∈ state.checkpoint.basis, Canonical state.context s.table g.polynomial) →
        s.table.arity = state.context.variables → ∀ r ∈ c.polynomials, RawValid state.context r) ∧
      s'.table = s.table := by
  have H : Holds ((decode state limits).run s)
      (fun c s' => c.context = state.context ∧
        c.polynomials.toList = state.checkpoint.basis.toList.map
          (fun g => g.polynomial.toRaw state.context.field s.table) ∧ s'.table = s.table)
      (fun _ _ => True) := by
    unfold decode
    rw [holds_bind]
    refine holds_of_ok (fun out s1 hrun => ?_)
    rw [holds_pure]
    obtain ⟨h1, h2⟩ := decodeBasis_spec hrun
    exact ⟨rfl, h1, h2⟩
  obtain ⟨hc, hl, ht⟩ := H.ok h
  refine ⟨hc, ?_, fun hcan hT r hr => ?_, ht⟩
  · rw [hl, List.map_map]; rfl
  · rw [← Array.mem_toList_iff, hl, List.mem_map] at hr
    obtain ⟨g, hg, rfl⟩ := hr
    exact rawValid_toRaw hT (hcan g (by simpa using hg))

@[expose] public section

/-- **Finalization yields the candidate property.** If the candidate
polynomials denote a packed basis that `Interreduced` describes for `I`, they
denote a reduced Gröbner basis of `I` in strictly decreasing leading-monomial
order: for `I = Ideal.span F` this is `CandidateSpec`. -/
theorem candidate_of_basis {T : MonomialTable} {basis : Array BasisElement}
    {polys : Array RawPolynomial}
    {I : Ideal (MvPolynomial (Fin context.variables) (K context.field))}
    (hd : polys.toList.map (denoteRaw context) = denotes context T basis)
    (hG : IsGroebnerBasis (order context) {x | x ∈ denotes context T basis} I)
    (hR : IsReduced (order context) {x | x ∈ denotes context T basis})
    (hs : ∀ i j : Fin basis.size, i < j →
      (order context).toSyn ((order context).degree (denotePoly context T basis[j].polynomial)) <
        (order context).toSyn ((order context).degree (denotePoly context T basis[i].polynomial))) :
    IsGroebnerBasis (order context) {g | g ∈ polys.toList.map (denoteRaw context)} I ∧
      IsReduced (order context) {g | g ∈ polys.toList.map (denoteRaw context)} ∧
      ∀ i j : Fin polys.size, i < j →
        (order context).toSyn ((order context).degree (denoteRaw context polys[j])) <
          (order context).toSyn ((order context).degree (denoteRaw context polys[i])) := by
  have hsize : polys.size = basis.size := by
    have := congrArg List.length hd; simpa [denotes] using this
  have hget : ∀ k (hk : k < polys.size), denoteRaw context polys[k] =
      denotePoly context T (basis[k]'(hsize ▸ hk)).polynomial := by
    intro k hk
    have := congrArg (·[k]?) hd
    simp only [List.getElem?_map, Array.getElem?_toList, denotes] at this
    rw [Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem (hsize ▸ hk)] at this
    simpa using this
  rw [hd]
  refine ⟨hG, hR, fun i j hij => ?_⟩
  simp only [Fin.getElem_fin]
  rw [hget i i.isLt, hget j j.isLt]
  exact hs ⟨i, hsize ▸ i.isLt⟩ ⟨j, hsize ▸ j.isLt⟩ hij

end

/--
info: '_private.HexGroebnerTheory.Refines.Final.0.HexGroebnerTheory.Refines.Final.interreduce_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms interreduce_spec
/--
info: '_private.HexGroebnerTheory.Refines.Final.0.HexGroebnerTheory.Refines.Final.decode_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms decode_spec
/-- info: 'HexGroebnerTheory.Refines.Final.step_interreduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_interreduce
/-- info: 'HexGroebnerTheory.Refines.Final.closure_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms closure_holds
/-- info: 'HexGroebnerTheory.Refines.Final.candidate_of_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms candidate_of_basis

end HexGroebnerTheory.Refines.Final
