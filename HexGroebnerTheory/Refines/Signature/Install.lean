/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Signature.Syzygies
public import HexGroebnerTheory.Signature.Cover
import all HexGroebner.Native
import all HexGroebner.NativeGather
import all HexGroebner.NativeSignature
import all HexGroebner.Signature.Pairs

@[expose] public section

/-! Pair installation of signature F4 (`Native.Signature.installCore`).

The pairs of element `n` are those with every `i < n`. A pair of equal ranks is
singular; any other is regular, and its signature has the Schreyer exponent
vector `pairSig` of `x`, the element of larger rank, against the other element
`y`. A successful installation (status `1`) only grows the monomial module each
syzygy set generates, adds only signatures of regular pairs with coprime leading
monomials, covers every regular coprime pair by the syzygy set of its index, and
leaves every other regular pair covered or pending (`installCore_spec`). The
last section connects the packed vectors to the signature theory: `pairSig` is
the Schreyer monomial of the J-pair signature `Label.jsig`, and a coprime pair's
signature is a Koszul syzygy signature (`koszul`). -/

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Native Hex.Groebner.Native.Signature
open Buffer

/-- The pair `(i, n)` oriented as `(x, y)` with `x` the element of larger rank.
For equal ranks (a singular pair, never formed) it is `(n, i)`; no statement
uses that case. -/
def orientPair (rank : Array Nat) (i n : Nat) : Nat × Nat :=
  if rank[i]! > rank[n]! then (i, n) else (n, i)

/-- Schreyer exponent vector of the signature of the pair `(x, y)`:
`sig(x) + lcm(lead x, lead y) - lead x`. -/
def pairSig (arity : Nat) (leads sigs : ByteArray) (x y : Nat) : Nat → Nat := fun v =>
  vecAt arity sigs x v + max (vecAt arity leads x v) (vecAt arity leads y v) - vecAt arity leads x v

/-- The leading monomials of `x` and `y` are coprime. -/
def Coprime (arity : Nat) (leads : ByteArray) (x y : Nat) : Prop :=
  ∀ v < arity, vecAt arity leads x v = 0 ∨ vecAt arity leads y v = 0

/-- The outputs `sets'`, `pendingIndex`, `pendingExps` after the pairs `i < k`
of element `n`. -/
structure Installed (arity n : Nat) (leads sigs index : ByteArray) (rank : Array Nat)
    (sets : Array Syzygies) (k : Nat) (sets' : Array Syzygies) (pendingIndex pendingExps : ByteArray) :
    Prop where
  size : sets'.size = sets.size
  valid : ∀ j < sets'.size, sets'[j]!.valid arity = true
  old : ∀ j < sets.size, ∀ m < sets[j]!.size, sets'[j]!.Covers arity (sets[j]!.member arity m)
  new : ∀ j < sets.size, ∀ m < sets'[j]!.size,
    (∃ m' < sets[j]!.size, ∀ v < arity, sets'[j]!.member arity m v = sets[j]!.member arity m' v) ∨
    ∃ i < k, rank[i]! ≠ rank[n]! ∧ Coprime arity leads (orientPair rank i n).1 (orientPair rank i n).2 ∧
      read index 4 (4 * (orientPair rank i n).1) = j ∧
      ∀ v < arity, sets'[j]!.member arity m v = pairSig arity leads sigs (orientPair rank i n).1 (orientPair rank i n).2 v
  pairs : ∀ i < k, rank[i]! ≠ rank[n]! →
    sets'[read index 4 (4 * (orientPair rank i n).1)]!.Covers arity
        (pairSig arity leads sigs (orientPair rank i n).1 (orientPair rank i n).2) ∨
      ∃ t < pendingIndex.size / 4, read pendingIndex 4 (4 * t) = read index 4 (4 * (orientPair rank i n).1) ∧
        ∀ v < arity, vecAt arity pendingExps t v = pairSig arity leads sigs (orientPair rank i n).1 (orientPair rank i n).2 v
  coprime : ∀ i < k, rank[i]! ≠ rank[n]! →
    Coprime arity leads (orientPair rank i n).1 (orientPair rank i n).2 →
    sets'[read index 4 (4 * (orientPair rank i n).1)]!.Covers arity
      (pairSig arity leads sigs (orientPair rank i n).1 (orientPair rank i n).2)
  indexSize : pendingIndex.size % 4 = 0
  expsSize : pendingExps.size = 4 * arity * (pendingIndex.size / 4)
  pending : ∀ t < pendingIndex.size / 4, ∃ i < k, rank[i]! ≠ rank[n]! ∧
    ¬Coprime arity leads (orientPair rank i n).1 (orientPair rank i n).2 ∧
    read pendingIndex 4 (4 * t) = read index 4 (4 * (orientPair rank i n).1) ∧
    ∀ v < arity, vecAt arity pendingExps t v = pairSig arity leads sigs (orientPair rank i n).1 (orientPair rank i n).2 v

namespace Installed

variable {arity n : Nat} {leads sigs index : ByteArray} {rank : Array Nat} {sets : Array Syzygies}
  {k : Nat} {sets' : Array Syzygies} {pendingIndex pendingExps : ByteArray}

theorem start (hv : ∀ j < sets.size, sets[j]!.valid arity = true) :
    Installed arity n leads sigs index rank sets 0 sets ByteArray.empty ByteArray.empty where
  size := rfl
  valid := hv
  old _ _ m hm := ⟨m, hm, Divides.refl _ _⟩
  new _ _ m hm := .inl ⟨m, hm, fun _ _ => rfl⟩
  pairs _ hi := absurd hi (Nat.not_lt_zero _)
  coprime _ hi := absurd hi (Nat.not_lt_zero _)
  indexSize := rfl
  expsSize := rfl
  pending _ ht := absurd ht (Nat.not_lt_zero _)

/-- Pair `k` changes no output: it is singular or already covered. -/
theorem next (h : Installed arity n leads sigs index rank sets k sets' pendingIndex pendingExps)
    (hk : rank[k]! ≠ rank[n]! → sets'[read index 4 (4 * (orientPair rank k n).1)]!.Covers arity
        (pairSig arity leads sigs (orientPair rank k n).1 (orientPair rank k n).2)) :
    Installed arity n leads sigs index rank sets (k + 1) sets' pendingIndex pendingExps where
  size := h.size
  valid := h.valid
  old := h.old
  new j hj m hm := (h.new j hj m hm).imp id fun ⟨i, hi, r⟩ => ⟨i, by omega, r⟩
  pairs i hi hr := by
    rcases Nat.lt_or_ge i k with hi' | hi'
    · exact h.pairs i hi' hr
    · obtain rfl : i = k := by omega
      exact .inl (hk hr)
  coprime i hi hr hc := by
    rcases Nat.lt_or_ge i k with hi' | hi'
    · exact h.coprime i hi' hr hc
    · obtain rfl : i = k := by omega
      exact hk hr
  indexSize := h.indexSize
  expsSize := h.expsSize
  pending t ht := let ⟨i, hi, r⟩ := h.pending t ht; ⟨i, by omega, r⟩

theorem covers_set! {sets' : Array Syzygies} {ix : Nat} {set : Syzygies} (hix : ix < sets'.size)
    (hs : ∀ m < sets'[ix]!.size, set.Covers arity (sets'[ix]!.member arity m)) (j : Nat)
    {x : Nat → Nat} (hx : sets'[j]!.Covers arity x) : (sets'.set! ix set)[j]!.Covers arity x := by
  by_cases hj : ix = j
  · subst hj
    rw [Array.getElem!_set!_self _ _ _ hix]
    exact Syzygies.Covers.mono hs hx
  · rwa [Array.getElem!_set!_ne _ _ _ _ hj]

/-- Pair `k` inserts its signature (vector `q`) into the set of its index. -/
theorem insert (h : Installed arity n leads sigs index rank sets k sets' pendingIndex pendingExps)
    (hk : rank[k]! ≠ rank[n]!) (hc : Coprime arity leads (orientPair rank k n).1 (orientPair rank k n).2)
    (hix : read index 4 (4 * (orientPair rank k n).1) < sets.size) {q : ByteArray}
    (hq : ∀ v < arity, queryVec q 0 v = pairSig arity leads sigs (orientPair rank k n).1 (orientPair rank k n).2 v)
    {set : Syzygies} {inserted : Bool} {w : Nat}
    (hins : sets'[read index 4 (4 * (orientPair rank k n).1)]!.insert arity q 0 = some (set, inserted, w)) :
    Installed arity n leads sigs index rank sets (k + 1)
      (sets'.set! (read index 4 (4 * (orientPair rank k n).1)) set) pendingIndex pendingExps := by
  generalize hix' : read index 4 (4 * (orientPair rank k n).1) = ix at hix hins
  have hix2 : ix < sets'.size := h.size ▸ hix
  obtain ⟨hv, hold, hcov, hnew, -, -⟩ :=
    Syzygies.insert_spec (h.valid ix hix2) hins
  exact {
    size := by rw [Array.size_set!]; exact h.size
    valid := fun j hj => by
      rw [Array.size_set!] at hj
      by_cases hjx : ix = j
      · subst hjx; rw [Array.getElem!_set!_self _ _ _ hix2]; exact hv
      · rw [Array.getElem!_set!_ne _ _ _ _ hjx]; exact h.valid j hj
    old := fun j hj m hm => covers_set! hix2 hold j (h.old j hj m hm)
    new := fun j hj m hm => by
      by_cases hjx : ix = j
      · subst hjx
        rw [Array.getElem!_set!_self _ _ _ hix2] at hm ⊢
        rcases hnew m hm with ⟨m', hm', he⟩ | he
        · rcases h.new ix hj m' hm' with ⟨m'', hm'', he'⟩ | ⟨i, hi, hr, hco, hii, he'⟩
          · exact .inl ⟨m'', hm'', fun v hv => (he v hv).trans (he' v hv)⟩
          · exact .inr ⟨i, by omega, hr, hco, hii, fun v hv => (he v hv).trans (he' v hv)⟩
        · exact .inr ⟨k, by omega, hk, hc, hix', fun v hv => (he v hv).trans (hq v hv)⟩
      · rw [Array.getElem!_set!_ne _ _ _ _ hjx] at hm ⊢
        exact (h.new j hj m hm).imp id fun ⟨i, hi, r⟩ => ⟨i, by omega, r⟩
    pairs := fun i hi hr => by
      rcases Nat.lt_or_ge i k with hi' | hi'
      · exact (h.pairs i hi' hr).imp (covers_set! hix2 hold _) id
      · obtain rfl : i = k := by omega
        left
        rw [hix', Array.getElem!_set!_self _ _ _ hix2]
        exact hcov.congr fun v hv => (hq v hv).symm
    coprime := fun i hi hr hci => by
      rcases Nat.lt_or_ge i k with hi' | hi'
      · exact covers_set! hix2 hold _ (h.coprime i hi' hr hci)
      · obtain rfl : i = k := by omega
        rw [hix', Array.getElem!_set!_self _ _ _ hix2]
        exact hcov.congr fun v hv => (hq v hv).symm
    indexSize := h.indexSize
    expsSize := h.expsSize
    pending := fun t ht => let ⟨i, hi, r⟩ := h.pending t ht; ⟨i, by omega, r⟩ }

/-- Pair `k` becomes pending with index `ix` and the packed vector `p` of `q`
appended to `pendingExps`. -/
theorem push (h : Installed arity n leads sigs index rank sets k sets' pendingIndex pendingExps)
    (hk : rank[k]! ≠ rank[n]!) (hnc : ¬Coprime arity leads (orientPair rank k n).1 (orientPair rank k n).2)
    {q p : ByteArray}
    (hq : ∀ v < arity, queryVec q 0 v = pairSig arity leads sigs (orientPair rank k n).1 (orientPair rank k n).2 v)
    (hps : p.size = pendingExps.size + 4 * arity)
    (hpo : ∀ o, o + 4 ≤ pendingExps.size → read p 4 o = read pendingExps 4 o)
    (hpn : ∀ v < arity, read p 4 (pendingExps.size + 4 * v) = read q 8 (8 * v)) :
    Installed arity n leads sigs index rank sets (k + 1) sets'
      (write (pendingIndex ++ { data := #[0, 0, 0, 0] }) 4 pendingIndex.size
        (read index 4 (4 * (orientPair rank k n).1))) p := by
  have hc : pendingIndex.size = 4 * (pendingIndex.size / 4) := by have := h.indexSize; omega
  have hzs : (pendingIndex ++ { data := #[0, 0, 0, 0] }).size = pendingIndex.size + 4 := by
    rw [ByteArray.size_append]; rfl
  have hsz : (write (pendingIndex ++ { data := #[0, 0, 0, 0] }) 4 pendingIndex.size
      (read index 4 (4 * (orientPair rank k n).1))).size / 4 = (pendingIndex.size / 4) + 1 := by
    rw [MatrixBytes.size_write', hzs]; omega
  have hro : ∀ t < (pendingIndex.size / 4), read (write (pendingIndex ++ { data := #[0, 0, 0, 0] }) 4 pendingIndex.size
      (read index 4 (4 * (orientPair rank k n).1))) 4 (4 * t) = read pendingIndex 4 (4 * t) := fun t ht => by
    rw [MatrixBytes.read_write_disjoint _ _ _ _ _ _ (by omega), read_append_left (by omega)]
  have hrn : read (write (pendingIndex ++ { data := #[0, 0, 0, 0] }) 4 pendingIndex.size
      (read index 4 (4 * (orientPair rank k n).1))) 4 (4 * (pendingIndex.size / 4)) = read index 4 (4 * (orientPair rank k n).1) := by
    rw [← hc, MatrixBytes.read_write_self _ _ _ _ (by omega)]
    exact Nat.mod_eq_of_lt (MatrixBytes.read_lt _ _ _)
  have hve : ∀ t < pendingIndex.size / 4, ∀ v < arity,
      vecAt arity p t v = vecAt arity pendingExps t v := fun t ht v hv => by
    simp only [vecAt]
    have he : 4 * (arity * t + v) = 4 * arity * t + 4 * v := by ring
    rw [hpo _ (by rw [h.expsSize, he]; exact slot_le ht hv)]
  have hvn : ∀ v < arity, vecAt arity p (pendingIndex.size / 4) v =
      pairSig arity leads sigs (orientPair rank k n).1 (orientPair rank k n).2 v := fun v hv => by
    simp only [vecAt]
    rw [(show 4 * (arity * (pendingIndex.size / 4) + v) = pendingExps.size + 4 * v by rw [h.expsSize]; ring), hpn v hv]
    simpa [queryVec] using hq v hv
  exact {
    size := h.size
    valid := h.valid
    old := h.old
    new := fun j hj m hm => (h.new j hj m hm).imp id fun ⟨i, hi, r⟩ => ⟨i, by omega, r⟩
    pairs := fun i hi hr => by
      rw [hsz]
      rcases Nat.lt_or_ge i k with hi' | hi'
      · refine (h.pairs i hi' hr).imp id fun ⟨t, ht, hti, htv⟩ => ⟨t, by omega, ?_, ?_⟩
        · rw [hro t ht]; exact hti
        · intro v hv; rw [hve t ht v hv]; exact htv v hv
      · obtain rfl : i = k := by omega
        exact .inr ⟨(pendingIndex.size / 4), by omega, hrn, hvn⟩
    coprime := fun i hi hr hci => by
      rcases Nat.lt_or_ge i k with hi' | hi'
      · exact h.coprime i hi' hr hci
      · obtain rfl : i = k := by omega
        exact absurd hci hnc
    indexSize := by rw [MatrixBytes.size_write', hzs]; omega
    expsSize := by rw [hsz, hps, h.expsSize]; ring
    pending := fun t ht => by
      rw [hsz] at ht
      rcases Nat.lt_or_ge t (pendingIndex.size / 4) with ht' | ht'
      · obtain ⟨i, hi, hr, hnc', hti, htv⟩ := h.pending t ht'
        exact ⟨i, by omega, hr, hnc', by rw [hro t ht']; exact hti,
          fun v hv => by rw [hve t ht' v hv]; exact htv v hv⟩
      · obtain rfl : t = (pendingIndex.size / 4) := by omega
        exact ⟨k, by omega, hk, hnc, hrn, hvn⟩ }

end Installed

/-- The coordinate loop of pair `(x, y)`: the query reads back `pairSig`, the
coprime flag implies coprime leading monomials and a clear wide flag means every
coordinate fits `u32`. -/
private theorem coords {arity x y : Nat} {leads sigs q : ByteArray} (hq : q.size = 8 * arity)
    {c : ByteArray × Bool × Bool}
    (hc : c = (forIn (List.range' 0 arity) (q, true, false) (fun v (s : ByteArray × Bool × Bool) =>
      (if (Native.read leads 4 (4 * (arity * x + v)) != 0 &&
            Native.read leads 4 (4 * (arity * y + v)) != 0) = true then
        if Native.read sigs 4 (4 * (arity * x + v)) + max (Native.read leads 4 (4 * (arity * x + v)))
            (Native.read leads 4 (4 * (arity * y + v))) - Native.read leads 4 (4 * (arity * x + v)) ≥
            2 ^ 32 then
          pure (ForInStep.yield (write s.1 8 (8 * v) (Native.read sigs 4 (4 * (arity * x + v)) +
            max (Native.read leads 4 (4 * (arity * x + v))) (Native.read leads 4 (4 * (arity * y + v))) -
            Native.read leads 4 (4 * (arity * x + v))), false, true))
        else
          pure (ForInStep.yield (write s.1 8 (8 * v) (Native.read sigs 4 (4 * (arity * x + v)) +
            max (Native.read leads 4 (4 * (arity * x + v))) (Native.read leads 4 (4 * (arity * y + v))) -
            Native.read leads 4 (4 * (arity * x + v))), false, s.2.2))
      else
        if Native.read sigs 4 (4 * (arity * x + v)) + max (Native.read leads 4 (4 * (arity * x + v)))
            (Native.read leads 4 (4 * (arity * y + v))) - Native.read leads 4 (4 * (arity * x + v)) ≥
            2 ^ 32 then
          pure (ForInStep.yield (write s.1 8 (8 * v) (Native.read sigs 4 (4 * (arity * x + v)) +
            max (Native.read leads 4 (4 * (arity * x + v))) (Native.read leads 4 (4 * (arity * y + v))) -
            Native.read leads 4 (4 * (arity * x + v))), s.2.1, true))
        else
          pure (ForInStep.yield (write s.1 8 (8 * v) (Native.read sigs 4 (4 * (arity * x + v)) +
            max (Native.read leads 4 (4 * (arity * x + v))) (Native.read leads 4 (4 * (arity * y + v))) -
            Native.read leads 4 (4 * (arity * x + v))), s.2.1, s.2.2)) : Id _))).run) :
    c.1.size = 8 * arity ∧ (∀ v < arity, queryVec c.1 0 v = pairSig arity leads sigs x y v) ∧
      (c.2.1 = true → Coprime arity leads x y) ∧
      (c.2.2 = false → ∀ v < arity, pairSig arity leads sigs x y v < 2 ^ 32) ∧
      (c.2.1 = false → ¬Coprime arity leads x y) := by
  subst hc
  refine forIn_run (Q := fun c : ByteArray × Bool × Bool => c.1.size = 8 * arity ∧
      (∀ v < arity, queryVec c.1 0 v = pairSig arity leads sigs x y v) ∧
      (c.2.1 = true → Coprime arity leads x y) ∧
      (c.2.2 = false → ∀ v < arity, pairSig arity leads sigs x y v < 2 ^ 32) ∧
      (c.2.1 = false → ¬Coprime arity leads x y))
    (I := fun pref c => c.1.size = 8 * arity ∧
      (∀ v < pref.length, read c.1 8 (8 * v) = pairSig arity leads sigs x y v) ∧
      (c.2.1 = true → ∀ v < pref.length, vecAt arity leads x v = 0 ∨ vecAt arity leads y v = 0) ∧
      (c.2.2 = false → ∀ v < pref.length, pairSig arity leads sigs x y v < 2 ^ 32) ∧
      (c.2.1 = false → ∃ v < pref.length, vecAt arity leads x v ≠ 0 ∧ vecAt arity leads y v ≠ 0))
    (J := fun _ => False) ?_ ⟨hq, nofun, fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (by simp)⟩ ?_
  · intro pref v suff hxs c hcI r hr
    obtain ⟨rfl, hv⟩ := range_split hxs
    obtain ⟨hs, hr8, hco, hwi, hnc⟩ := hcI
    have hlt : pairSig arity leads sigs x y pref.length < 2 ^ 64 := by
      have := MatrixBytes.read_lt sigs 4 (4 * (arity * x + pref.length))
      simp only [pairSig, vecAt]
      have := MatrixBytes.read_lt leads 4 (4 * (arity * y + pref.length))
      omega
    have hw : ∀ c : ByteArray × Bool × Bool, c.1.size = 8 * arity →
        (write c.1 8 (8 * pref.length) (pairSig arity leads sigs x y pref.length)).size = 8 * arity ∧
        ∀ u < (pref ++ [pref.length]).length,
          read (write c.1 8 (8 * pref.length) (pairSig arity leads sigs x y pref.length)) 8 (8 * u) =
            if u < pref.length then read c.1 8 (8 * u) else pairSig arity leads sigs x y pref.length :=
      fun c hcs => ⟨by rw [MatrixBytes.size_write', hcs], fun u hu => by
        rw [List.length_append, List.length_singleton] at hu
        split
        · rw [MatrixBytes.read_write_disjoint _ _ _ _ _ _ (by omega)]
        · obtain rfl : u = pref.length := by omega
          rw [MatrixBytes.read_write_self _ _ _ _ (by omega), Nat.mod_eq_of_lt (by simpa using hlt)]⟩
    obtain ⟨hws, hwr⟩ := hw c hs
    have hreads : ∀ u < (pref ++ [pref.length]).length,
        read (write c.1 8 (8 * pref.length) (pairSig arity leads sigs x y pref.length)) 8 (8 * u) =
          pairSig arity leads sigs x y u := fun u hu => by
      rw [hwr u hu]
      split
      · exact hr8 u (by assumption)
      · rw [List.length_append, List.length_singleton] at hu
        obtain rfl : u = pref.length := by omega
        rfl
    have hlen : (pref ++ [pref.length]).length = pref.length + 1 := by simp
    split_ifs at hr with h1 h2 h3
    all_goals subst hr
    · exact ⟨hws, hreads, nofun, nofun, fun _ => ⟨pref.length, by rw [hlen]; omega, by simpa [vecAt] using h1⟩⟩
    · refine ⟨hws, hreads, nofun, fun hf u hu => ?_, fun _ => ⟨pref.length, by rw [hlen]; omega, by simpa [vecAt] using h1⟩⟩
      rw [hlen] at hu
      rcases Nat.lt_or_ge u pref.length with hu' | hu'
      · exact hwi hf u hu'
      · obtain rfl : u = pref.length := by omega
        exact Nat.lt_of_not_ge h2
    · refine ⟨hws, hreads, fun hf u hu => ?_, nofun, fun hf => let ⟨u, hu, hne⟩ := hnc hf; ⟨u, by rw [hlen]; omega, hne⟩⟩
      rw [hlen] at hu
      rcases Nat.lt_or_ge u pref.length with hu' | hu'
      · exact hco hf u hu'
      · obtain rfl : u = pref.length := by omega
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, not_not] at h1
        by_cases ha : vecAt arity leads x pref.length = 0
        · exact .inl ha
        · exact .inr (h1 ha)
    · refine ⟨hws, hreads, fun hf u hu => ?_, fun hf u hu => ?_, fun hf => let ⟨u, hu, hne⟩ := hnc hf; ⟨u, by rw [hlen]; omega, hne⟩⟩
      · rw [hlen] at hu
        rcases Nat.lt_or_ge u pref.length with hu' | hu'
        · exact hco hf u hu'
        · obtain rfl : u = pref.length := by omega
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, not_not] at h1
          by_cases ha : vecAt arity leads x pref.length = 0
          · exact .inl ha
          · exact .inr (h1 ha)
      · rw [hlen] at hu
        rcases Nat.lt_or_ge u pref.length with hu' | hu'
        · exact hwi hf u hu'
        · obtain rfl : u = pref.length := by omega
          exact Nat.lt_of_not_ge h3
  · rintro c (⟨hs, hr8, hco, hwi, hnc⟩ | hf)
    swap; exact hf.elim
    simp only [List.length_range'] at hr8 hco hwi hnc
    refine ⟨hs, fun v hv => by simpa [queryVec] using hr8 v hv, fun h v hv => hco h v hv, hwi,
      fun hf hC => ?_⟩
    obtain ⟨u, hu, ha, hb⟩ := hnc hf
    exact (hC u hu).elim ha hb

/-- The packing loop of a pending signature appends the `u32` words of `q`. -/
private theorem pack {arity : Nat} {q e : ByteArray}
    (hw : ∀ v < arity, read q 8 (8 * v) < 2 ^ 32) {p : ByteArray}
    (hp : p = (forIn (List.range' 0 arity) e (fun v (s : ByteArray) =>
      (pure (ForInStep.yield (push32 s (Native.read q 8 (8 * v)))) : Id _))).run) :
    p.size = e.size + 4 * arity ∧ (∀ o, o + 4 ≤ e.size → read p 4 o = read e 4 o) ∧
      ∀ v < arity, read p 4 (e.size + 4 * v) = read q 8 (8 * v) := by
  subst hp
  refine forIn_run (Q := fun p : ByteArray => p.size = e.size + 4 * arity ∧
      (∀ o, o + 4 ≤ e.size → read p 4 o = read e 4 o) ∧
      ∀ v < arity, read p 4 (e.size + 4 * v) = read q 8 (8 * v))
    (I := fun pref p => p.size = e.size + 4 * pref.length ∧
      (∀ o, o + 4 ≤ e.size → read p 4 o = read e 4 o) ∧
      ∀ v < pref.length, read p 4 (e.size + 4 * v) = read q 8 (8 * v))
    (J := fun _ => False) ?_ ⟨rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_
  · intro pref v suff hxs p ⟨hs, ho, hn⟩ r hr
    obtain ⟨rfl, hv⟩ := range_split hxs
    subst hr
    refine ⟨by simp [hs]; ring, fun o hoe => ?_, fun u hu => ?_⟩
    · rw [read_push32_lt _ _ (by omega)]; exact ho o hoe
    · simp only [List.length_append, List.length_singleton] at hu
      rcases Nat.lt_or_ge u pref.length with hu' | hu'
      · rw [read_push32_lt _ _ (by omega)]; exact hn u hu'
      · obtain rfl : u = pref.length := by omega
        rw [← hs, read_push32_self _ (hw _ hv)]
  · rintro p (⟨hs, ho, hn⟩ | hf)
    swap; exact hf.elim
    simp only [List.length_range'] at hs hn
    exact ⟨hs, ho, hn⟩

/-- `installCore` on success (status `1`): see `Installed`. -/
theorem installCore_spec {arity n : Nat} {leads sigs index : ByteArray} {rank : Array Nat}
    {sets : Array Syzygies} {plan : Install}
    (hp : installCore arity n leads sigs index rank sets = plan) (h : plan.status = 1) :
    Installed arity n leads sigs index rank sets n plan.sets plan.pendingIndex plan.pendingExps := by
  unfold installCore at hp
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at hp
  split at hp
  · subst hp
    exact absurd h (by decide)
  rename_i hg
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Array.any_eq_true,
    not_exists, Bool.not_eq_true', not_le, not_lt, Decidable.not_not] at hg
  have hn := hg.1.1.1.1.1.1.1.2
  have hval := hg.1.2
  have hv : ∀ j < sets.size, sets[j]!.valid arity = true := fun j hj => by
    rw [getElem!_pos sets j hj]; simpa using hval j hj
  revert h
  subst hp
  refine forIn_bind (P := fun r : Install => r.status = 1 →
      Installed arity n leads sigs index rank sets n r.sets r.pendingIndex r.pendingExps)
    (I := fun pref b => b.1 = none ∧ ∀ k < pref.length, read index 4 (4 * k) < sets.size)
    (J := fun b => b.1 = some {}) ?_ ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_
  · intro pref k suff hxs b hb r hr
    obtain ⟨rfl, -⟩ := range_split hxs
    split_ifs at hr with hk
    all_goals subst hr
    · rfl
    · refine ⟨rfl, fun t ht => ?_⟩
      simp only [List.length_append, List.length_singleton] at ht
      rcases Nat.lt_or_ge t pref.length with ht' | ht'
      · exact hb.2 t ht'
      · obtain rfl : t = pref.length := by omega
        exact Nat.lt_of_not_ge hk
  intro b hb
  rcases hb with ⟨h1, hix⟩ | h1
  swap
  · simp only [h1]
    intro h
    exact absurd h (by decide)
  simp only [List.length_range'] at hix
  simp only [h1]
  have hx : ∀ i < n, (orientPair rank i n).1 < index.size / 4 := fun i hi => by
    unfold orientPair; split <;> dsimp only <;> omega
  refine forIn_bind (P := fun r : Install => r.status = 1 →
      Installed arity n leads sigs index rank sets n r.sets r.pendingIndex r.pendingExps)
    (I := fun pref b => b.1 = none ∧ b.2.2.1.status = 1 ∧ b.2.2.2.1.size = 8 * arity ∧
      Installed arity n leads sigs index rank sets pref.length b.2.1 b.2.2.1.pendingIndex
        b.2.2.1.pendingExps)
    (J := fun b => b.1 = some {}) ?_
    ⟨rfl, rfl, show (Array.replicate (8 * arity) (0 : UInt8)).size = _ from Array.size_replicate,
      Installed.start hv⟩ ?_
  · intro pref i suff hxs b hb r hr
    obtain ⟨rfl, hi⟩ := range_split hxs
    obtain ⟨-, hst, hqs, hI⟩ := hb
    have hlen : (pref ++ [pref.length]).length = pref.length + 1 := by simp
    by_cases hsing : (rank[pref.length]! == rank[n]!) = true
    · simp only [hsing, ↓reduceIte] at hr
      subst hr
      refine ⟨rfl, hst, hqs, ?_⟩
      rw [hlen]
      exact hI.next fun h => absurd (beq_iff_eq.mp hsing) h
    simp only [hsing, Bool.false_eq_true, ↓reduceIte] at hr
    have hreg : rank[pref.length]! ≠ rank[n]! := fun h => hsing (beq_iff_eq.mpr h)
    have hxy : (if rank[pref.length]! > rank[n]! then (pref.length, n) else (n, pref.length)) =
        orientPair rank pref.length n := rfl
    rw [hxy] at hr
    have hixs : read index 4 (4 * (orientPair rank pref.length n).1) < sets.size := hix _ (hx _ hi)
    obtain ⟨c, hc, hr⟩ := run_bind_eq hr
    obtain ⟨hcs, hcq, hcc, hcw, hcn⟩ := coords hqs hc
    by_cases hcop : c.2.1 = true
    · simp only [hcop, ↓reduceIte] at hr
      split at hr
      · rename_i set' ins w hins
        subst hr
        refine ⟨rfl, hst, hcs, ?_⟩
        rw [hlen]
        exact hI.insert hreg (hcc hcop) hixs hcq hins
      · subst hr
        rfl
    simp only [hcop, Bool.false_eq_true, ↓reduceIte] at hr
    by_cases hf : (b.2.1[read index 4 (4 * (orientPair rank pref.length n).1)]!.findHint arity
        b.2.2.2.2[read index 4 (4 * (orientPair rank pref.length n).1)]! c.1 0).1 = true
    · simp only [hf, ↓reduceIte] at hr
      subst hr
      refine ⟨rfl, hst, hcs, ?_⟩
      rw [hlen]
      exact hI.next fun _ => (Syzygies.findHint_sound hf).congr fun v hv => (hcq v hv).symm
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hr
    by_cases hw : c.2.2 = true
    · simp only [hw, ↓reduceIte] at hr
      subst hr
      rfl
    simp only [hw, Bool.false_eq_true, ↓reduceIte] at hr
    obtain ⟨p, hp, hr⟩ := run_bind_eq hr
    have hw' : ∀ v < arity, read c.1 8 (8 * v) < 2 ^ 32 := fun v hv => by
      have := hcq v hv
      simp only [queryVec, Nat.zero_add] at this
      rw [this]
      exact hcw (by simpa using hw) v hv
    obtain ⟨hps, hpo, hpn⟩ := pack hw' hp
    subst hr
    refine ⟨rfl, hst, hcs, ?_⟩
    rw [hlen]
    exact hI.push hreg (hcn (by simpa using hcop)) hcq hps hpo hpn
  intro b hb
  rcases hb with ⟨h1, -, -, hI⟩ | h1
  · simp only [h1]
    intro _
    simp only [List.length_range'] at hI
    exact hI
  · simp only [h1]
    intro h
    exact absurd h (by decide)

/-- The Lean body of the extern installation is `installPortable`. That the C
implementation agrees with this body is the project's trust assumption. -/
theorem install_eq (arity n : Nat) (leads sigs index : ByteArray) (rank : Array Nat)
    (sets : Array Syzygies) :
    Native.Signature.install arity n leads sigs index rank sets =
      installPortable arity n leads sigs index rank sets := rfl

/-- A successful plan from either path is `installCore`'s. -/
theorem plan_eq {c : Bool} {arity n : Nat} {leads sigs index : ByteArray} {rank : Array Nat}
    {sets : Array Syzygies}
    (h : (if c = true then Native.Signature.install arity n leads sigs index rank sets
      else installCore arity n leads sigs index rank sets).status = 1) :
    (if c = true then Native.Signature.install arity n leads sigs index rank sets
      else installCore arity n leads sigs index rank sets) =
      installCore arity n leads sigs index rank sets := by
  split
  · rename_i hc
    simp only [hc, ↓reduceIte, install_eq, installPortable] at h
    rw [install_eq, installPortable]
    split
    · rename_i ha
      simp only [ha, ↓reduceIte] at h
      exact absurd h (by decide)
    · rfl
  · rfl

/-! # Queueing the pending signatures -/

/-- Total degree of vector `k` of a packed u32 batch. -/
def degree (arity : Nat) (exps : ByteArray) (k : Nat) : Nat :=
  ((List.range arity).map (vecAt arity exps k)).sum

theorem degree_eq (arity : Nat) (exps : ByteArray) (k : Nat) :
    List.foldl (fun b v => b + (Packed.read .u32 exps (k * arity + v)).toNat) 0 (List.range' 0 arity) =
      degree arity exps k := by
  have gen : ∀ (l : List Nat) (init : Nat),
      List.foldl (fun b v => b + (Packed.read .u32 exps (k * arity + v)).toNat) init l =
        init + (l.map (vecAt arity exps k)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons v l ih =>
      intro init
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, MatrixBytes.packed_read]
      simp only [vecAt]
      rw [show (k * arity + v) * Width.bytes .u32 = 4 * (arity * k + v) by
        simp only [Width.bytes]; ring, show Width.u32.bytes = 4 from rfl]
      omega
  rw [gen, degree, List.range_eq_range', Nat.zero_add]

/-- Entry `k` of `plan` appended to the pending class `e`. -/
def Pending.add (arity : Nat) (plan : Install) (e : Hex.Groebner.Signature.Pending) (k : Nat) :
    Hex.Groebner.Signature.Pending :=
  { e with index := e.index ++ plan.pendingIndex.extract (4 * k) (4 * k + 4)
           exps := e.exps ++ plan.pendingExps.extract (4 * arity * k) (4 * arity * k + 4 * arity) }

/-- Entry `a` of `plan` appended to the pending class `e` by `copySlice`, as
`State.install` appends it. -/
def Pending.copy (arity : Nat) (plan : Install) (a : Nat) (e : Hex.Groebner.Signature.Pending) :
    Hex.Groebner.Signature.Pending :=
  { e with index := plan.pendingIndex.copySlice (4 * a) e.index e.index.size 4 false
           exps := plan.pendingExps.copySlice (4 * arity * a) e.exps e.exps.size (4 * arity) false }

/-- One step of the queueing loop of `State.install`: entry `a` of `plan` joins
the class of its degree, modified in place when the class exists. -/
def enqueue (arity : Nat) (plan : Install) (b : Std.TreeMap Nat Hex.Groebner.Signature.Pending)
    (a : Nat) : Std.TreeMap Nat Hex.Groebner.Signature.Pending :=
  if degree arity plan.pendingExps a ∈ b then
    b.modify (degree arity plan.pendingExps a) (Pending.copy arity plan a)
  else b.insert (degree arity plan.pendingExps a) (Pending.copy arity plan a {})

/-- One `enqueue` step changes only the class of the entry's degree, which gains
the entry, and adds that class when it was absent. -/
theorem enqueue_getD (arity : Nat) (plan : Install) (q : Std.TreeMap Nat Hex.Groebner.Signature.Pending)
    (k d : Nat) :
    (enqueue arity plan q k).getD d {} =
        (if degree arity plan.pendingExps k = d then Pending.copy arity plan k (q.getD d {})
          else q.getD d {}) ∧
      (d ∈ enqueue arity plan q k ↔ d ∈ q ∨ degree arity plan.pendingExps k = d) := by
  unfold enqueue
  split
  · rename_i hm
    refine ⟨?_, ?_⟩
    · rw [Std.TreeMap.getD_modify]
      by_cases hk : degree arity plan.pendingExps k = d
      · subst hk
        simp only [Nat.compare_eq_eq, ↓reduceIte]
        rw [Std.TreeMap.getElem?_eq_some_getD (fallback := {}) hm]
        rfl
      · simp [hk]
    · rw [Std.TreeMap.mem_modify]
      by_cases hk : degree arity plan.pendingExps k = d
      · subst hk; simp [hm]
      · simp [hk]
  · rename_i hm
    refine ⟨?_, ?_⟩
    · rw [Std.TreeMap.getD_insert]
      by_cases hk : degree arity plan.pendingExps k = d
      · subst hk
        simp [Std.TreeMap.getD_eq_fallback hm]
      · simp [hk]
    · rw [Std.TreeMap.mem_insert]
      simp only [Nat.compare_eq_eq]
      constructor
      · rintro (h | h)
        · exact .inr h
        · exact .inl h
      · rintro (h | h)
        · exact .inr h
        · exact .inl h

/-- The queueing loop of `State.install` over the entries `ks`: each degree class
gains, in order, the entries of its degree. -/
theorem queue_fold (arity : Nat) (plan : Install) (ks : List Nat)
    (q : Std.TreeMap Nat Hex.Groebner.Signature.Pending) (d : Nat) :
    (ks.foldl (enqueue arity plan) q).getD d {} =
        (ks.filter (degree arity plan.pendingExps · = d)).foldl (Pending.add arity plan) (q.getD d {}) ∧
      (d ∈ ks.foldl (enqueue arity plan) q ↔ d ∈ q ∨ ∃ k ∈ ks, degree arity plan.pendingExps k = d) := by
  induction ks generalizing q with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (enqueue arity plan q k)
    obtain ⟨e1, e2⟩ := enqueue_getD arity plan q k d
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [e1]
      by_cases hk : degree arity plan.pendingExps k = d
      · simp only [hk, ↓reduceIte, List.filter_cons, decide_true, List.foldl_cons]
        congr 1
        simp only [Pending.copy, Pending.add, copySlice_end, Nat.add_comm (4 * k),
          Nat.add_comm (4 * arity * k)]
      · simp only [hk, ↓reduceIte, List.filter_cons, decide_false, Bool.false_eq_true]
    · rw [e2]
      by_cases hk : degree arity plan.pendingExps k = d
      · simp [hk]
      · simp [hk]

/-- `State.degreeFrom` sums the coordinates `base + v`, `v < count`. -/
theorem degreeFrom_eq (exps : ByteArray) (base count acc : Nat) :
    Hex.Groebner.Signature.State.degreeFrom exps base count acc =
      List.foldl (fun b v => b + (Packed.read .u32 exps (base + v)).toNat) acc
        (List.range' 0 count) := by
  induction count generalizing acc with
  | zero => rfl
  | succ c ih =>
    rw [Hex.Groebner.Signature.State.degreeFrom, ih, List.range'_concat, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    have shift : ∀ (l : List Nat) (x a : Nat),
        List.foldl (fun b v => b + (Packed.read .u32 exps (base + v)).toNat) (a + x) l =
          List.foldl (fun b v => b + (Packed.read .u32 exps (base + v)).toNat) a l + x := by
      intro l
      induction l with
      | nil => intro x a; rfl
      | cons v l ih' => intro x a; simp only [List.foldl_cons]; rw [← ih']; congr 1; omega
    rw [shift]
    simp

/-- `State.enqueueFrom` is the queueing fold over the entries `k, …, k + count - 1`. -/
theorem enqueueFrom_eq (arity : Nat) (plan : Install) (k count : Nat)
    (q : Std.TreeMap Nat Hex.Groebner.Signature.Pending) :
    Hex.Groebner.Signature.State.enqueueFrom arity plan.pendingIndex plan.pendingExps k count q =
      (List.range' k count).foldl (enqueue arity plan) q := by
  induction count generalizing k q with
  | zero => rfl
  | succ c ih =>
    rw [Hex.Groebner.Signature.State.enqueueFrom, ih, List.range'_succ, List.foldl_cons]
    congr 1
    have hd : Hex.Groebner.Signature.State.degreeFrom plan.pendingExps (k * arity) arity 0 =
        degree arity plan.pendingExps k := by
      rw [degreeFrom_eq, degree_eq]
    simp only [enqueue, hd]
    rfl

/-- A successful `State.install` runs `installCore` to status `1`, replaces the
syzygy sets by the plan's and queues each pending entry into the class of its
degree; nothing else changes, and the table is unchanged. -/
theorem State.install_spec {context : Context} {limits : Limits}
    {state state' : Hex.Groebner.Signature.State} {n : Nat} {s s' : Workspace}
    (h : (state.install context limits n).run.run s = (.ok state', s')) {plan : Install}
    (hp : installCore context.variables n state.leads state.sigs state.labels.index state.rank
      state.syzygies = plan) :
    plan.status = 1 ∧ s'.table = s.table ∧
      state' = { state with
        syzygies := plan.sets
        pending := (List.range (plan.pendingIndex.size / 4)).foldl (enqueue context.variables plan)
          state.pending } := by
  open Queue in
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
  by_cases hst : ((if b = true then Native.Signature.install context.variables n state.leads state.sigs
      state.labels.index state.rank state.syzygies else installCore context.variables n state.leads
      state.sigs state.labels.index state.rank state.syzygies).status != 1) = true
  · simp only [hst, ↓reduceIte] at h
    obtain ⟨_, _, ht, -⟩ := bind_ok.1 h
    simp only [throw_ok] at ht
  simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hst
  rw [plan_eq hst] at h hst
  rw [hp] at h hst
  obtain ⟨_, s₃, hsp, h⟩ := bind_ok.1 h
  obtain ⟨_, s₄, hal, h⟩ := bind_ok.1 h
  obtain ⟨_, s₅, hb, h⟩ := bind_ok.1 h
  simp only [Hex.Groebner.Signature.State.bump, modify_ok] at hb
  obtain ⟨_, s₆, hsp', h⟩ := bind_ok.1 h
  rw [pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨-, rfl⟩ := spend_ok.1 hsp
  obtain ⟨-, rfl⟩ := spend_ok.1 hsp'
  subst hb
  refine ⟨hst, (Normalize.allocate_ok hal).1, ?_⟩
  rw [enqueueFrom_eq, List.range_eq_range']

theorem Pending.add_sigs (arity : Nat) (plan : Install) (e : Hex.Groebner.Signature.Pending)
    (ks : List Nat) : (ks.foldl (Pending.add arity plan) e).sigs = e.sigs := by
  induction ks generalizing e with
  | nil => rfl
  | cons k ks ih => exact ih _

/-- After a successful `State.install`, the class of degree `d` is the old class
with the plan's entries of degree `d` appended in order (its `sigs` unchanged),
and a class is present when it was or when it gained an entry. -/
theorem State.install_pending {context : Context} {limits : Limits}
    {state state' : Hex.Groebner.Signature.State} {n : Nat} {s s' : Workspace}
    (h : (state.install context limits n).run.run s = (.ok state', s')) {plan : Install}
    (hp : installCore context.variables n state.leads state.sigs state.labels.index state.rank
      state.syzygies = plan) (d : Nat) :
    state'.pending.getD d {} =
        ((List.range (plan.pendingIndex.size / 4)).filter
          (degree context.variables plan.pendingExps · = d)).foldl (Pending.add context.variables plan)
          (state.pending.getD d {}) ∧
      (d ∈ state'.pending ↔ d ∈ state.pending ∨
        ∃ k < plan.pendingIndex.size / 4, degree context.variables plan.pendingExps k = d) := by
  obtain ⟨-, -, rfl⟩ := State.install_spec h hp
  obtain ⟨h1, h2⟩ := queue_fold context.variables plan (List.range (plan.pendingIndex.size / 4))
    state.pending d
  exact ⟨h1, h2.trans (by simp)⟩

/-! # The pair signatures in the signature theory -/

section Theory

variable {arity : Nat} {K : Type*} [Field K] {m : MonomialOrder (Fin arity)} {r : ℕ}
  {f : Fin r → MvPolynomial (Fin arity) K}

/-- The packed rows `k ≤ n` denote the labels `lab k`: `leads` row `k` is the
leading monomial of `(lab k).poly`, `sigs` row `k` the Schreyer monomial of
`(lab k).sig`, and `index` entry `k` its index. -/
structure Denotes (n : Nat) (leads sigs index : ByteArray)
    (lab : Nat → HexGroebnerTheory.Signature.Label m f) : Prop where
  lead : ∀ k ≤ n, ∀ v : Fin arity, vecAt arity leads k v = m.degree (lab k).poly v
  sig : ∀ k ≤ n, ∀ v : Fin arity, vecAt arity sigs k v = (lab k).sig.schreyer v
  index : ∀ k ≤ n, read index 4 (4 * k) = (lab k).sig.index

theorem orientPair_le {rank : Array Nat} {i n : Nat} (hi : i < n) :
    (orientPair rank i n).1 ≤ n ∧ (orientPair rank i n).2 ≤ n := by
  unfold orientPair; split <;> dsimp only <;> omega

/-- For a regular pair the oriented `y` has the smaller ratio, given ranks that
order the ratios. -/
theorem orientPair_ratio {rank : Array Nat} {n i : Nat} {lab : Nat → HexGroebnerTheory.Signature.Label m f}
    (hrank : ∀ a ≤ n, ∀ b ≤ n, rank[a]! < rank[b]! →
      HexGroebnerTheory.Signature.Label.RatioLt m f (lab a) (lab b))
    (hi : i < n) (hr : rank[i]! ≠ rank[n]!) :
    HexGroebnerTheory.Signature.Label.RatioLt m f (lab (orientPair rank i n).2)
      (lab (orientPair rank i n).1) := by
  unfold orientPair
  split
  · exact hrank n le_rfl i hi.le (by assumption)
  · exact hrank i hi.le n le_rfl (by omega)

/-- `pairSig` is the Schreyer monomial of the J-pair signature, of index `ix x`. -/
theorem pairSig_eq {n : Nat} {leads sigs index : ByteArray}
    {lab : Nat → HexGroebnerTheory.Signature.Label m f} (hd : Denotes n leads sigs index lab)
    {x y : Nat} (hx : x ≤ n) (hy : y ≤ n) :
    (∀ v : Fin arity, pairSig arity leads sigs x y v =
      (HexGroebnerTheory.Signature.Label.jsig m f (lab x) (lab y)).schreyer v) ∧
    read index 4 (4 * x) = (HexGroebnerTheory.Signature.Label.jsig m f (lab x) (lab y)).index := by
  refine ⟨fun v => ?_, hd.index x hx⟩
  have hs := hd.sig x hx v
  have hlx := hd.lead x hx v
  have hly := hd.lead y hy v
  simp only [HexGroebnerTheory.Signature.Term.schreyer] at hs ⊢
  simp only [pairSig, HexGroebnerTheory.Signature.Label.jsig, HexGroebnerTheory.Signature.Label.lcm,
    HexGroebnerTheory.Signature.Term.shift_mono, HexGroebnerTheory.Signature.Term.shift_index,
    Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.sup_apply] at hs ⊢
  rw [hs, hlx, hly]
  have : m.degree (lab x).poly v ≤ m.degree (lab x).poly v ⊔ m.degree (lab y).poly v := le_sup_left
  omega

/-- For coprime leading monomials the J-pair signature is `lm(y)·sig x`. -/
theorem jsig_coprime {n : Nat} {leads sigs index : ByteArray}
    {lab : Nat → HexGroebnerTheory.Signature.Label m f} (hd : Denotes n leads sigs index lab)
    {x y : Nat} (hx : x ≤ n) (hy : y ≤ n) (hc : Coprime arity leads x y) :
    HexGroebnerTheory.Signature.Label.jsig m f (lab x) (lab y) =
      HexGroebnerTheory.Signature.Term.shift (m.degree (lab y).poly) (lab x).sig := by
  unfold HexGroebnerTheory.Signature.Label.jsig HexGroebnerTheory.Signature.Label.lcm
  congr 1
  ext v
  have h := hc v v.isLt
  rw [hd.lead x hx v, hd.lead y hy v] at h
  simp only [Finsupp.tsub_apply, Finsupp.sup_apply]
  omega

/-- Koszul criterion for an installed coprime pair: given exact labels and
ranks ordering the ratios, the signature of a regular pair with coprime leading
monomials is a syzygy signature. -/
theorem koszul {rank : Array Nat} {n i : Nat} {leads sigs index : ByteArray}
    {lab : Nat → HexGroebnerTheory.Signature.Label m f} (hd : Denotes n leads sigs index lab)
    (hrank : ∀ a ≤ n, ∀ b ≤ n, rank[a]! < rank[b]! →
      HexGroebnerTheory.Signature.Label.RatioLt m f (lab a) (lab b))
    (hexact : ∀ k ≤ n, (lab k).poly ≠ 0 ∧
      HexGroebnerTheory.Signature.Labelled m f (lab k).sig (lab k).poly)
    (hi : i < n) (hr : rank[i]! ≠ rank[n]!)
    (hc : Coprime arity leads (orientPair rank i n).1 (orientPair rank i n).2) :
    HexGroebnerTheory.Signature.Syzygy m f
      (HexGroebnerTheory.Signature.Label.jsig m f (lab (orientPair rank i n).1)
        (lab (orientPair rank i n).2)) := by
  obtain ⟨hx, hy⟩ := orientPair_le (rank := rank) hi
  rw [jsig_coprime hd hx hy hc]
  exact HexGroebnerTheory.Signature.Syzygy.koszul (hexact _ hx) (hexact _ hy)
    (orientPair_ratio hrank hi hr)

end Theory

/-- info: 'HexGroebnerTheory.Refines.Signature.installCore_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.installCore_spec

/-- info: 'HexGroebnerTheory.Refines.Signature.State.install_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.State.install_spec

/-- info: 'HexGroebnerTheory.Refines.Signature.State.install_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.State.install_pending

/-- info: 'HexGroebnerTheory.Refines.Signature.pairSig_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.pairSig_eq

/-- info: 'HexGroebnerTheory.Refines.Signature.koszul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.koszul

end HexGroebnerTheory.Refines.Signature
