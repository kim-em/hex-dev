/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.RootFactors
public import HexRealClosureTheory.RootOrder
public import HexRealClosureTheory.YunInvariant
public import HexRealClosureTheory.ZeroFactor

public section

/-!
# Correctness of root assembly from Yun factors

Interprets `Roots.factorEntries` and `Roots.assemble` through a coefficient map `φ` into a real
closed field `K` that preserves the field operations and zero test. `Entry.value` is the value
of an emitted root. `factorEntries_spec` shows the completed entries are exactly the roots of the
input factors with their labels, and for the factors produced by `Yun.decomposeRaw`,
`factorEntries_multiplicity`, `factorEntries_complete` and `factorEntries_roots` show each label
is the root multiplicity in the input and every root is listed.

`assemble_spec` lifts this through the removal of the power of `X`: a successful finite result
lists exactly the roots of the input with their multiplicities, each once (`assemble_nodup`),
and `assemble_all` shows the `all` output occurs exactly for the zero polynomial. `RootTotal`
combines these with sorting.
-/

namespace Hex.RealClosure.Roots
open HexPolyTheory.Interpret

variable {E : Type u} {K : Type v} {Ctx : Type w} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Sub E] [Mul E] [NatCast E] [Neg E] [Inv E] [Div E]
variable [DecidableEq Ctx]
variable [Field K] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
variable (φ : E → K) (hz : ∀ a, φ a = 0 ↔ a = 0)
variable (h1 : φ 1 = 1) (ha : ∀ a b, φ (a + b) = φ a + φ b)
variable (hs : ∀ a b, φ (a - b) = φ a - φ b)
variable (hm : ∀ a b, φ (a * b) = φ a * φ b)
variable (hnat : ∀ n : Nat, φ (n : E) = (n : K))
variable {sign : E → Int} (hsign : ∀ a, sign a = (SignType.sign (φ a) : Int))
variable (hn : ∀ a, φ (-a) = -φ a) (hi : ∀ a, φ a⁻¹ = (φ a)⁻¹)

/-- Interpret a completed root while retaining its emitted multiplicity. -/
@[expose] noncomputable def Entry.value {context : Ctx} (entry : Entry sign context) : K :=
  entry.root.value φ hz h1 ha hs hm hnat hsign

omit [Div E] in
include hz h1 ha hs hm hnat hsign hn hi in
/-- Successful factor completion emits exactly the roots of the actual input
factors, each with the label supplied by that factor. -/
theorem factorEntries_spec {context : Ctx} (factors : List (DensePoly E × Nat))
    {out : List (Entry sign context)}
    (accepted : factorEntries sign context factors = .ok out) (x : K) (label : Nat) :
    (∃ entry ∈ out, entry.value φ hz h1 ha hs hm hnat hsign = x ∧
      entry.multiplicity = label) ↔
    ∃ factor ∈ factors, (interpret φ hz factor.1).IsRoot x ∧ factor.2 = label := by
  induction factors generalizing out with
  | nil =>
    have empty : out = [] := by simpa [factorEntries_nil] using accepted.symm
    simp [empty]
  | cons factor factors ih =>
    obtain ⟨positive, completion, entries, _, remaining, output⟩ := factorEntries_cons accepted
    have coverage := completion.coverage φ hz h1 ha hs hm hnat hsign hn hi x
    rw [← completion.roots.entries_values φ hz h1 ha hs hm hnat hsign] at coverage
    rw [output]
    simp only [List.mem_append, List.mem_map, Entry.value]
    constructor
    · rintro ⟨entry, member | member, value, multiplicity⟩
      · obtain ⟨root, present, rfl⟩ := member
        refine ⟨factor, List.mem_cons_self, ?_, multiplicity⟩
        exact coverage.mp (List.mem_map.mpr ⟨root, present, value⟩)
      · obtain ⟨other, present, root, same⟩ := (ih remaining).mp ⟨entry, member, value, multiplicity⟩
        exact ⟨other, List.mem_cons_of_mem _ present, root, same⟩
    · rintro ⟨other, member, root, same⟩
      rcases List.mem_cons.mp member with rfl | present
      · obtain ⟨root, present, value⟩ := List.mem_map.mp (coverage.mpr root)
        exact ⟨⟨root, other.2, positive⟩, Or.inl ⟨root, present, rfl⟩, value, same⟩
      · obtain ⟨entry, member, value, multiplicity⟩ := (ih remaining).mpr ⟨other, present, root, same⟩
        exact ⟨entry, Or.inr member, value, multiplicity⟩


include hz h1 ha hs hm hnat hsign hn hi in
/-- Labels attached to roots of actual Yun factors equal the input's root
multiplicity. The raw coefficient type needs no field instance. -/
theorem factorEntries_multiplicity
    {context : Ctx} (p : DensePoly E)
    {unit : E} {factors : Array (DensePoly E × Nat)}
    (decomposed : Yun.decomposeRaw p = .factors unit factors)
    {out : List (Entry sign context)}
    (accepted : factorEntries sign context factors.toList = .ok out)
    {entry : Entry sign context} (member : entry ∈ out) :
    (interpret φ hz p).rootMultiplicity (entry.value φ hz h1 ha hs hm hnat hsign) =
      entry.multiplicity := by
  have degree : 0 < p.natDegree := by
    by_contra h
    have zeroDegree : p.natDegree = 0 := Nat.eq_zero_of_not_pos h
    have nonzero := (Yun.decompose_unit p unit factors decomposed).2
    have empty : factors = #[] := by
      have same := decomposed
      simp only [Yun.decomposeRaw, nonzero, Bool.false_eq_true, zeroDegree,
        ↓reduceIte, Yun.Decomposition.factors.injEq] at same
      exact same.2.symm
    have output : out = [] := by simpa [empty, factorEntries_nil] using accepted.symm
    simp [output] at member
  have mapped := Yun.map_decomposeRaw φ hz hs hm hi hnat p
  rw [decomposed] at mapped
  have produced : Yun.decomposeRaw (DensePoly.Interpret.map φ hz p) =
      .factors (φ unit) (factors.map fun factor =>
        (DensePoly.Interpret.map φ hz factor.1, factor.2)) := mapped.symm
  have components := Yun.decompose_factor (DensePoly.Interpret.map φ hz p)
    (by simpa only [DensePoly.Interpret.map_degree] using degree) _ _ produced
  obtain ⟨factor, present, root, label⟩ :=
    (factorEntries_spec φ hz h1 ha hs hm hnat hsign hn hi factors.toList accepted
      (entry.value φ hz h1 ha hs hm hnat hsign) entry.multiplicity).mp
        ⟨entry, member, rfl, rfl⟩
  have component := components (DensePoly.Interpret.map φ hz factor.1, factor.2)
    (Array.mem_map.mpr ⟨factor, Array.mem_toList_iff.mp present, rfl⟩)
  rw [interpret_map] at root ⊢
  exact ((component.roots _).mp root).trans label

omit [Div E] in
include hz h1 ha hs hm hnat hsign hn hi in
/-- Completed factors list every mathematical root at most once when their
labels are distinct and each label is the original multiplicity. -/
private theorem factorEntries_nodup
    (p : DensePoly E) (factors : List (DensePoly E × Nat))
    (hlabels : factors.Pairwise (fun a b => a.2 < b.2))
    {context : Ctx} {out : List (Entry sign context)}
    (accepted : factorEntries sign context factors = .ok out)
    (hvalues : ∀ entry ∈ out,
      (interpret φ hz p).rootMultiplicity
        (entry.value φ hz h1 ha hs hm hnat hsign) = entry.multiplicity) :
    (out.map (Entry.value φ hz h1 ha hs hm hnat hsign)).Nodup := by
  induction factors generalizing out with
  | nil =>
    have empty : out = [] := by simpa [factorEntries_nil] using accepted.symm
    simp [empty]
  | cons factor rest ih =>
    obtain ⟨positive, completion, entries, _, remaining, output⟩ :=
      factorEntries_cons accepted
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hlabels
    have hvaluesTail : ∀ entry ∈ entries,
        (interpret φ hz p).rootMultiplicity
          (entry.value φ hz h1 ha hs hm hnat hsign) = entry.multiplicity := by
      intro entry member
      apply hvalues
      rw [output]
      exact List.mem_append.mpr (Or.inr member)
    have htailNo := ih htail remaining hvaluesTail
    have hheadNo :
        ((completion.roots.entries.map fun root =>
          (⟨root, factor.2, positive⟩ : Entry sign context)).map
          (Entry.value φ hz h1 ha hs hm hnat hsign)).Nodup := by
      simpa only [List.map_map, Function.comp_def, Entry.value,
        Isolation.Output.entries_values] using
        completion.nodup φ hz h1 ha hs hm hnat hsign hn hi
    rw [output, List.map_append, List.nodup_append]
    refine ⟨hheadNo, htailNo, ?_⟩
    intro x hx y hy same
    have hx' : x ∈ completion.roots.entries.map
        (Isolation.Root.value φ hz h1 ha hs hm hnat hsign) := by
      simpa only [List.map_map, Function.comp_def, Entry.value] using hx
    obtain ⟨root, hroot, rfl⟩ := List.mem_map.mp hx'
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hy
    have hrootEntry : (⟨root, factor.2, positive⟩ : Entry sign context) ∈ out := by
      rw [output]
      apply List.mem_append.mpr
      exact Or.inl (List.mem_map.mpr ⟨root, hroot, rfl⟩)
    have hrootMult := hvalues _ hrootEntry
    change (interpret φ hz p).rootMultiplicity
      (root.value φ hz h1 ha hs hm hnat hsign) = factor.2 at hrootMult
    have hentryMult := hvaluesTail entry hentry
    have heq : factor.2 = entry.multiplicity := by
      rw [same] at hrootMult
      exact hrootMult.symm.trans hentryMult
    obtain ⟨other, hother, _, hlabel⟩ :=
      (factorEntries_spec φ hz h1 ha hs hm hnat hsign hn hi
        rest remaining (entry.value φ hz h1 ha hs hm hnat hsign)
        entry.multiplicity).mp ⟨entry, hentry, rfl, rfl⟩
    exact (Nat.ne_of_lt (hhead other hother)) (heq.trans hlabel.symm)

include hz h1 ha hs hm hnat hsign hn hi in
/-- Every input root occurs among the completed actual Yun factors with its
original multiplicity. This statement is tied to both producer results. -/
theorem factorEntries_complete
    {context : Ctx} (p : DensePoly E) (nonzero : interpret φ hz p ≠ 0)
    {unit : E} {factors : Array (DensePoly E × Nat)}
    (decomposed : Yun.decomposeRaw p = .factors unit factors)
    {out : List (Entry sign context)}
    (accepted : factorEntries sign context factors.toList = .ok out)
    (x : K) (root : (interpret φ hz p).IsRoot x) :
    ∃ entry ∈ out, entry.value φ hz h1 ha hs hm hnat hsign = x ∧
      entry.multiplicity = (interpret φ hz p).rootMultiplicity x := by
  have mapped := Yun.map_decomposeRaw φ hz hs hm hi hnat p
  rw [decomposed] at mapped
  have produced : Yun.decomposeRaw (DensePoly.Interpret.map φ hz p) =
      .factors (φ unit) (factors.map fun factor =>
        (DensePoly.Interpret.map φ hz factor.1, factor.2)) := mapped.symm
  have rawNonzero : DensePoly.Interpret.map φ hz p ≠ 0 := by
    intro zero
    apply nonzero
    rw [interpret_map, zero, HexPolyTheory.toPolynomial_zero]
  rw [interpret_map] at root
  obtain ⟨scalar, components, computed, component, member, label, root⟩ :=
    Yun.decompose_root (DensePoly.Interpret.map φ hz p) x rawNonzero root
  rw [produced] at computed
  cases (Yun.Decomposition.factors.inj computed).2
  obtain ⟨factor, present, rfl⟩ := Array.mem_map.mp member
  rw [← interpret_map] at root label
  exact (factorEntries_spec φ hz h1 ha hs hm hnat hsign hn hi factors.toList accepted
    x ((interpret φ hz p).rootMultiplicity x)).mpr
      ⟨factor, Array.mem_toList_iff.mpr present, root, label⟩

include hz h1 ha hs hm hnat hsign hn hi in
/-- Actual Yun completion has exact coverage and multiplicities over the
common ambient field, including the empty output for a nonzero constant. -/
theorem factorEntries_roots
    {context : Ctx} (p : DensePoly E) (nonzero : interpret φ hz p ≠ 0)
    {unit : E} {factors : Array (DensePoly E × Nat)}
    (decomposed : Yun.decomposeRaw p = .factors unit factors)
    {out : List (Entry sign context)}
    (accepted : factorEntries sign context factors.toList = .ok out)
    (x : K) (label : Nat) :
    (∃ entry ∈ out, entry.value φ hz h1 ha hs hm hnat hsign = x ∧
      entry.multiplicity = label) ↔
    (interpret φ hz p).IsRoot x ∧ label = (interpret φ hz p).rootMultiplicity x := by
  constructor
  · rintro ⟨entry, member, value, multiplicity⟩
    have exactLabel := factorEntries_multiplicity φ hz h1 ha hs hm hnat hsign hn hi
      p decomposed accepted member
    rw [value] at exactLabel
    refine ⟨(Polynomial.rootMultiplicity_pos nonzero).mp ?_, multiplicity.symm.trans exactLabel.symm⟩
    rw [exactLabel]
    exact entry.positive
  · rintro ⟨root, rfl⟩
    exact factorEntries_complete φ hz h1 ha hs hm hnat hsign hn hi p nonzero
      decomposed accepted x root

/-- If `assemble` returns the finite list `out` for `p`, then `p` is nonzero, the Yun decomposition
of `p` with its power of `X` removed gives some `unit` and `factors`, `factorEntries` accepts those
factors as `entries`, and `out` is `entries`, preceded by the point `0` with the removed exponent
when that exponent is positive. -/
private theorem assemble_result {context : Ctx} (p : DensePoly E)
    {out : List (Entry sign context)}
    (accepted : assemble sign context p = .ok (.finite out)) :
    p.isZero = false ∧ ∃ unit factors entries,
      Yun.decomposeRaw (ZeroFactor.remove p).1 = .factors unit factors ∧
      factorEntries sign context factors.toList = .ok entries ∧
      out = if positive : 0 < (ZeroFactor.remove p).2 then
        ⟨.point 0, (ZeroFactor.remove p).2, positive⟩ :: entries else entries := by
  by_cases zero : p.isZero = true
  · simp [assemble_eq, zero] at accepted
  · have nonzero : p.isZero = false := Bool.eq_false_of_ne_true zero
    cases decomposed : Yun.decomposeRaw (ZeroFactor.remove p).1 with
    | zero => simp [assemble_eq, nonzero, decomposed] at accepted
    | factors unit factors =>
      cases completed : factorEntries sign context factors.toList with
      | error error => simp [assemble_eq, nonzero, decomposed, completed] at accepted
      | ok entries =>
        refine ⟨nonzero, unit, factors, entries, rfl, completed, ?_⟩
        split
        · rename_i positive
          simpa [assemble_eq, nonzero, decomposed, completed, positive] using accepted.symm
        · rename_i positive
          simpa [assemble_eq, nonzero, decomposed, completed, positive] using accepted.symm

include hz h1 ha hs hm hnat hsign hn hi in
/-- Successful finite assembly covers exactly the original roots and their
positive original multiplicities, including the single restored zero root. -/
theorem assemble_spec
    {context : Ctx} (p : DensePoly E) {out : List (Entry sign context)}
    (accepted : assemble sign context p = .ok (.finite out)) (x : K) (label : Nat) :
    (∃ entry ∈ out, entry.value φ hz h1 ha hs hm hnat hsign = x ∧
      entry.multiplicity = label) ↔
    (interpret φ hz p).IsRoot x ∧ label = (interpret φ hz p).rootMultiplicity x := by
  obtain ⟨notZero, unit, factors, entries, decomposed, completed, output⟩ := assemble_result p accepted
  have nonzero : interpret φ hz p ≠ 0 := by
    intro zero
    have rawZero := (interpret_eq_zero φ hz p).mp zero
    subst p
    have isZero : (0 : DensePoly E).isZero = true :=
      (DensePoly.isZero_eq_true_iff _).mpr DensePoly.size_zero
    simp [isZero] at notZero
  have removed := ZeroFactor.remove_spec φ hz p nonzero
  have coverage := factorEntries_roots φ hz h1 ha hs hm hnat hsign hn hi
    (ZeroFactor.remove p).1 removed.1 decomposed completed x label
  rw [output]
  by_cases atZero : x = 0
  · subst x
    have noRoot : ¬ (interpret φ hz (ZeroFactor.remove p).1).IsRoot 0 := removed.2.1
    have multiplicity := ZeroFactor.remove_multiplicity φ hz p nonzero
    have root : (interpret φ hz p).IsRoot 0 ↔ 0 < (ZeroFactor.remove p).2 := by
      rw [← Polynomial.rootMultiplicity_pos nonzero, multiplicity]
    by_cases positive : 0 < (ZeroFactor.remove p).2
    · simp only [positive, ↓reduceDIte, List.mem_cons]
      rw [root, multiplicity]
      simp only [positive, true_and]
      constructor
      · rintro ⟨entry, same | member, value, label⟩
        · subst entry
          exact label.symm
        · exact False.elim (noRoot ((coverage.mp ⟨entry, member, value, label⟩).1))
      · intro label
        exact ⟨⟨.point 0, (ZeroFactor.remove p).2, positive⟩, Or.inl rfl,
          (hz 0).mpr rfl, label.symm⟩
    · simp only [positive, ↓reduceDIte, coverage, noRoot, root, false_and]
  · have originalRoots := ZeroFactor.remove_roots φ hz p nonzero x atZero
    have multiplicity := ZeroFactor.remove_rootMultiplicity φ hz p nonzero x atZero
    rw [originalRoots, multiplicity]
    by_cases positive : 0 < (ZeroFactor.remove p).2
    · simp only [positive, ↓reduceDIte, List.mem_cons]
      constructor
      · rintro ⟨entry, same | member, value, label⟩
        · subst entry
          have zeroValue : (⟨.point 0, (ZeroFactor.remove p).2, positive⟩ :
              Entry sign context).value φ hz h1 ha hs hm hnat hsign = 0 := (hz 0).mpr rfl
          exact False.elim (atZero (value.symm.trans zeroValue))
        · exact coverage.mp ⟨entry, member, value, label⟩
      · intro root
        obtain ⟨entry, member, value, label⟩ := coverage.mpr root
        exact ⟨entry, Or.inr member, value, label⟩
    · simpa only [positive, ↓reduceDIte] using coverage

include hz h1 ha hs hm hnat hsign hn hi in
/-- Successful finite assembly lists each original mathematical root once. -/
theorem assemble_nodup
    {context : Ctx} (p : DensePoly E) {out : List (Entry sign context)}
    (accepted : assemble sign context p = .ok (.finite out)) :
    (out.map (Entry.value φ hz h1 ha hs hm hnat hsign)).Nodup := by
  obtain ⟨notZero, unit, factors, entries, decomposed, completed, output⟩ :=
    assemble_result p accepted
  have nonzero : interpret φ hz p ≠ 0 := by
    intro zero
    have rawZero := (interpret_eq_zero φ hz p).mp zero
    subst p
    have isZero : (0 : DensePoly E).isZero = true :=
      (DensePoly.isZero_eq_true_iff _).mpr DensePoly.size_zero
    simp [isZero] at notZero
  have removed := ZeroFactor.remove_spec φ hz p nonzero
  have hlabels := Yun.decompose_labels (ZeroFactor.remove p).1 unit factors decomposed
  have hvalues : ∀ entry ∈ entries,
      (interpret φ hz (ZeroFactor.remove p).1).rootMultiplicity
        (entry.value φ hz h1 ha hs hm hnat hsign) = entry.multiplicity := by
    intro entry member
    exact factorEntries_multiplicity φ hz h1 ha hs hm hnat hsign hn hi
      (ZeroFactor.remove p).1 decomposed completed member
  have hfactorNo := factorEntries_nodup φ hz h1 ha hs hm hnat hsign hn hi
    (ZeroFactor.remove p).1 factors.toList hlabels completed hvalues
  rw [output]
  by_cases positive : 0 < (ZeroFactor.remove p).2
  · have noZero : 0 ∉ entries.map (Entry.value φ hz h1 ha hs hm hnat hsign) := by
      intro member
      obtain ⟨entry, present, value⟩ := List.mem_map.mp member
      have root := ((factorEntries_roots φ hz h1 ha hs hm hnat hsign hn hi
        (ZeroFactor.remove p).1 removed.1 decomposed completed
        0 entry.multiplicity).mp ⟨entry, present, value, rfl⟩).1
      exact removed.2.1 root
    have zeroValue : (⟨.point 0, (ZeroFactor.remove p).2, positive⟩ :
        Entry sign context).value φ hz h1 ha hs hm hnat hsign = 0 :=
      (hz 0).mpr rfl
    simpa [positive, zeroValue, noZero] using hfactorNo
  · simpa [positive] using hfactorNo

omit [Div E] in
include hz h1 ha hs hm hnat hsign hn hi in
/-- Every factor run lists its roots in strictly increasing order, because
each factor completion does. -/
theorem factorRuns_sorted {context : Ctx} (factors : List (DensePoly E × Nat))
    {runs : List (List (Entry sign context))}
    (accepted : factorRuns sign context factors = .ok runs) :
    ∀ run ∈ runs,
      (run.map (fun entry => entry.root.value φ hz h1 ha hs hm hnat hsign)).Pairwise (· < ·) := by
  induction factors generalizing runs with
  | nil =>
    have empty : runs = [] := by simpa [factorRuns] using accepted.symm
    simp [empty]
  | cons factor factors ih =>
    rcases factor with ⟨factor, label⟩
    by_cases positive : 0 < label
    · cases produced : Isolation.complete? sign context factor with
      | error error => simp [factorRuns, positive, produced] at accepted
      | ok result =>
        cases result with
        | none => simp [factorRuns, positive, produced] at accepted
        | some completion =>
          cases remaining : factorRuns sign context factors with
          | error error => simp [factorRuns, positive, produced, remaining] at accepted
          | ok rest =>
            have output : runs = completion.roots.entries.map
                (fun root => (⟨root, label, positive⟩ : Entry sign context)) :: rest := by
              simpa [factorRuns, positive, produced, remaining] using accepted.symm
            subst output
            intro run member
            rcases List.mem_cons.mp member with rfl | member
            · have sorted := completion.sorted φ hz h1 ha hs hm hnat hsign hn hi
              rw [← completion.roots.entries_values φ hz h1 ha hs hm hnat hsign] at sorted
              simpa only [List.map_map, Function.comp_def] using sorted
            · exact ih remaining run member
    · simp [factorRuns, positive] at accepted

include hz h1 ha hs hm hnat hsign hn hi in
/-- Every assembled run, including the extracted zero, is strictly increasing. -/
theorem assembleRuns_sorted {context : Ctx} (p : DensePoly E)
    {runs : List (List (Entry sign context))}
    (accepted : assembleRuns sign context p = .ok (.finite runs)) :
    ∀ run ∈ runs,
      (run.map (fun entry => entry.root.value φ hz h1 ha hs hm hnat hsign)).Pairwise (· < ·) := by
  by_cases zero : p.isZero = true
  · simp [assembleRuns, zero] at accepted
  · cases decomposed : Yun.decomposeRaw (ZeroFactor.remove p).1 with
    | zero => simp [assembleRuns, zero, decomposed] at accepted
    | factors unit factors =>
      cases completed : factorRuns sign context factors.toList with
      | error error => simp [assembleRuns, zero, decomposed, completed] at accepted
      | ok found =>
        have sorted := factorRuns_sorted φ hz h1 ha hs hm hnat hsign hn hi _ completed
        by_cases positive : 0 < (ZeroFactor.remove p).2
        · have output : runs = [⟨.point 0, (ZeroFactor.remove p).2, positive⟩] :: found := by
            simpa [assembleRuns, zero, decomposed, completed, positive] using accepted.symm
          subst output
          intro run member
          rcases List.mem_cons.mp member with rfl | member
          · simp
          · exact sorted run member
        · have output : runs = found := by
            simpa [assembleRuns, zero, decomposed, completed, positive] using accepted.symm
          subst output
          exact sorted

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
/-- The separate all-roots result is returned exactly for semantic zero. -/
theorem assemble_all {sign : E → Int} (context : Ctx) (p : DensePoly E) :
    assemble sign context p = .ok .all ↔ interpret φ hz p = 0 := by
  have raw : assemble sign context p = .ok .all ↔ p.isZero = true := by
    by_cases zero : p.isZero = true
    · simp [assemble_eq, zero]
    · cases decomposed : Yun.decomposeRaw (ZeroFactor.remove p).1 with
      | zero => simp [assemble_eq, zero, decomposed]
      | factors unit factors =>
        cases completed : factorEntries sign context factors.toList with
        | error error => simp [assemble_eq, zero, decomposed, completed]
        | ok entries =>
          by_cases positive : 0 < (ZeroFactor.remove p).2 <;>
            simp [assemble_eq, zero, decomposed, completed, positive]
  rw [raw, DensePoly.isZero_eq_true_iff, DensePoly.size_eq_zero_iff,
    interpret_eq_zero φ hz]

end Hex.RealClosure.Roots

/-- info: 'Hex.RealClosure.Roots.factorEntries_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Roots.factorEntries_spec

/-- info: 'Hex.RealClosure.Roots.factorEntries_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Roots.factorEntries_multiplicity
/-- info: 'Hex.RealClosure.Roots.factorEntries_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Roots.factorEntries_complete

/-- info: 'Hex.RealClosure.Roots.factorEntries_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Roots.factorEntries_roots
/-- info: 'Hex.RealClosure.Roots.assemble_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Roots.assemble_spec

/-- info: 'Hex.RealClosure.Roots.assembleRuns_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Roots.assembleRuns_sorted

/-- info: 'Hex.RealClosure.Roots.assemble_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Roots.assemble_all
/-- info: 'Hex.RealClosure.Roots.assemble_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Roots.assemble_nodup
