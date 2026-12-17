/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Basic
public import HexGroebnerTheory.Refines.TableIndex
public import Std.Do
meta import Std.Tactic.Do
import all HexGroebner.Monomial
import all HexGroebner.MonomialIndex
import all HexGroebner.Packed
import all HexGroebner.PackedWord

@[expose] public section

/-!
# Soundness of the hash-consed monomial arena

`TableValid T n` is the full invariant of a `MonomialTable` of arity `n`: the
`Coherent` packing facts, the cached hash of every identifier, injectivity of
the exponent vectors, and a hash index (`Index.IndexValid`) whose probe
sequences reach every identifier. It implies `Coherent`, holds for the empty
table at every hash width, and is preserved by `MonomialTable.internOwned`
(`Table.intern_spec`): a success returns the identifier of the requested
exponents, reusing the existing identifier whenever there is one, and a
failure returns the input table.
-/

namespace HexGroebnerTheory.Refines
open Hex.Groebner

/-- Coordinate `i` of an exponent vector, zero past its arity. -/
def coord {n : Nat} (v : Hex.Mono n) (i : Nat) : Nat := if h : i < n then v[i] else 0

/-- Additive coordinate hash of the first `k` coordinates of `f`, as
accumulated by `MonomialTable.internOwned` and `Native.Monomial.fill`. -/
def rawHash (f : Nat → Nat) : Nat → UInt64
  | 0 => 0
  | k + 1 => rawHash f k + (f k).toUInt64 * Native.Monomial.hashWeight k

/-- Sum of the first `k` values of `f`. -/
def rawSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rawSum f k + f k

/-- Support mask of the first `k` coordinates of `f`, bit `i % 64` per nonzero `f i`. -/
def rawMask (f : Nat → Nat) : Nat → UInt64
  | 0 => 0
  | k + 1 => if f k ≠ 0 then rawMask f k ||| ((1 : UInt64) <<< (k % 64).toUInt64) else rawMask f k

/-- The low `bits` bits of a hash, or the whole hash when `bits ≥ 64`. -/
def reduceHash (bits : Nat) (hash : UInt64) : UInt64 :=
  if bits < 64 then hash &&& (((1 : UInt64) <<< bits.toUInt64) - 1) else hash

/-- The cached hash of an exponent vector in a table with `bits` hash bits. -/
def hashOf (bits : Nat) {n : Nat} (v : Hex.Mono n) : UInt64 :=
  reduceHash bits (rawHash (coord v) n)

/-- An interning request read as an exponent vector. -/
def ofValues (n : Nat) (values : Array UInt64) : Hex.Mono n :=
  Hex.Vector.ofFn' fun i => (values[i.val]!).toNat

/-- The full monomial-arena invariant: the `Coherent` facts, the cached hash
of every identifier, and a valid hash index over all identifiers. -/
structure TableValid (T : MonomialTable) (n : Nat) : Prop where
  arity : T.arity = n
  exponents : T.exponents.size = T.count * n * T.width.bytes
  metadata : T.metadata.size = T.count * 24
  count : T.count ≤ 4294967295
  degree : ∀ id < T.count, T.degree id = ∑ i : Fin n, (vec T n id)[i]
  mask : ∀ id < T.count, T.mask id = maskOf (vec T n id)
  hash : ∀ id < T.count, T.hashAt id = hashOf T.hashBits (vec T n id)
  injective : ∀ a < T.count, ∀ b < T.count, vec T n a = vec T n b → a = b
  index : Index.IndexValid T.index T.count T.hashAt

namespace TableValid

theorem coherent {T : MonomialTable} {n : Nat} (h : TableValid T n) : Coherent T n :=
  ⟨h.arity, h.exponents, h.metadata, h.count, h.degree, h.mask, h.injective⟩

/-- The empty arena of arity `n` is valid for every hash width, in particular
for the default `hashBits := 64`. -/
theorem empty_bits (n bits : Nat) : TableValid { arity := n, hashBits := bits } n where
  arity := rfl
  exponents := by simp
  metadata := by simp
  count := Nat.zero_le _
  degree _ h := by simp at h
  mask _ h := by simp at h
  hash _ h := by simp at h
  injective _ h := by simp at h
  index := Index.IndexValid.empty' _

/-- The default empty arena, with full 64-bit hashes. -/
theorem empty (n : Nat) : TableValid { arity := n } n := empty_bits n 64

/-- A valid table passes the executable shape check. -/
private theorem shape {T : MonomialTable} {n : Nat} (h : TableValid T n) : T.shape = true := by
  unfold MonomialTable.shape
  simp only [h.exponents, h.metadata, h.arity, h.index.shape, beq_self_eq_true, Bool.and_self]

end TableValid


namespace Table

/-! Packed reads of the arena. -/

theorem slot_le {id i a k b : Nat} (hid : id < k) (hi : i < a) : (id * a + i) * b + b ≤ k * a * b := by
  have : id * a + i + 1 ≤ k * a := by
    have := Nat.mul_le_mul_right a (show id + 1 ≤ k by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have := Nat.mul_le_mul_right b this
  rwa [Nat.add_mul, Nat.one_mul] at this

theorem toNat_exponent (T : MonomialTable) (id i : Nat) :
    (T.exponent id i).toNat = Native.read T.exponents T.width.bytes ((id * T.arity + i) * T.width.bytes) :=
  Raw.toNat_read _ _ _

theorem exponent_lt (T : MonomialTable) (id i : Nat) : (T.exponent id i).toNat < 256 ^ T.width.bytes := by
  rw [toNat_exponent]; exact Raw.read_lt _ _ _

theorem degree_eq (T : MonomialTable) (id : Nat) :
    T.degree id = Native.read T.metadata 8 (id * 24) := by
  simp only [MonomialTable.degree, MonomialTable.metaWord, Raw.toNat_read64]
  congr 1; omega

theorem mask_eq (T : MonomialTable) (id : Nat) :
    (T.mask id).toNat = Native.read T.metadata 8 (id * 24 + 8) := by
  simp only [MonomialTable.mask, MonomialTable.metaWord, Raw.toNat_read64]
  congr 1; omega

theorem hashAt_eq (T : MonomialTable) (id : Nat) :
    (T.hashAt id).toNat = Native.read T.metadata 8 (id * 24 + 16) := by
  simp only [MonomialTable.hashAt, MonomialTable.metaWord, Raw.toNat_read64]
  congr 1; omega

@[simp] theorem getElem_vec (T : MonomialTable) (n id i : Nat) (hi : i < n) :
    (vec T n id)[i] = (T.exponent id i).toNat := by
  simp [vec]

theorem coord_vec (T : MonomialTable) (n id i : Nat) (hi : i < n) :
    coord (vec T n id) i = (T.exponent id i).toNat := by
  simp [coord, hi]

theorem coord_ofValues (n : Nat) (values : Array UInt64) (i : Nat) (hi : i < n) :
    coord (ofValues n values) i = (values[i]!).toNat := by
  simp [coord, hi, ofValues]

/-! Re-encoding at a wider exponent width. -/

private theorem widen_loop (T : MonomialTable) (w : Width) (k : Nat)
    (hfit : ∀ id < k, ∀ i < T.arity, (T.exponent id i).toNat < 256 ^ w.bytes) (E0 : ByteArray)
    (h0 : E0.size = 0) :
    let E := (List.range' 0 k).foldl (fun e id =>
      (List.range' 0 T.arity).foldl (fun e i => Packed.push w e (T.exponent id i)) e) E0
    E.size = k * T.arity * w.bytes ∧
      ∀ id < k, ∀ i < T.arity, Native.read E w.bytes ((id * T.arity + i) * w.bytes) = (T.exponent id i).toNat := by
  induction k with
  | zero => exact ⟨by simp [h0], fun id h => by omega⟩
  | succ k ih =>
    intro E
    obtain ⟨h1, h2⟩ := ih (fun id hid => hfit id (by omega))
    simp only [E]
    rw [List.range'_1_concat, List.foldl_append]
    simp only [List.foldl, Nat.zero_add]
    generalize List.foldl _ E0 (List.range' 0 k) = e at h1 h2
    obtain ⟨p1, p2, p3⟩ := Raw.pushes w (T.exponent k) T.arity e
    refine ⟨by rw [p1, h1]; ring, ?_⟩
    intro id hid i hi
    by_cases e' : id < k
    · rw [p2 _ _ (by rw [h1]; exact slot_le e' hi), h2 id e' i hi]
    · have : id = k := by omega
      subst this
      have := p3 i hi
      rw [h1, ← Nat.add_mul] at this
      rw [this, Nat.mod_eq_of_lt (hfit id (by omega) i hi)]

private theorem widen_spec (T : MonomialTable) (w : Width)
    (hfit : ∀ id < T.count, ∀ i < T.arity, (T.exponent id i).toNat < 256 ^ w.bytes) :
    ∃ E, T.widen w = { T with width := w, exponents := E } ∧ E.size = T.count * T.arity * w.bytes ∧
      ∀ id < T.count, ∀ i < T.arity, Native.read E w.bytes ((id * T.arity + i) * w.bytes) =
        (T.exponent id i).toNat := by
  unfold MonomialTable.widen
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  exact ⟨_, rfl, widen_loop T w T.count hfit _ rfl⟩


private theorem meta3 (md : ByteArray) (a b c : UInt64) :
    let M := MonomialTable.push64 (MonomialTable.push64 (MonomialTable.push64 md a) b) c
    M.size = md.size + 24 ∧
      (∀ len off, off + len ≤ md.size → Native.read M len off = Native.read md len off) ∧
      Native.read M 8 md.size = a.toNat ∧ Native.read M 8 (md.size + 8) = b.toNat ∧
      Native.read M 8 (md.size + 16) = c.toNat := by
  intro M
  have P : ∀ d v, (MonomialTable.push64 d v).size = d.size + 8 ∧
      (∀ len off, off + len ≤ d.size → Native.read (MonomialTable.push64 d v) len off = Native.read d len off) ∧
      Native.read (MonomialTable.push64 d v) 8 d.size = v.toNat := fun d v => Raw.push64 d v
  obtain ⟨a1, a2, a3⟩ := P md a
  obtain ⟨b1, b2, b3⟩ := P (MonomialTable.push64 md a) b
  obtain ⟨c1, c2, c3⟩ := P (MonomialTable.push64 (MonomialTable.push64 md a) b) c
  simp only [M]
  refine ⟨by omega, fun len off h => ?_, ?_, ?_, ?_⟩
  · rw [c2 _ _ (by omega), b2 _ _ (by omega), a2 _ _ h]
  · rw [c2 _ _ (by omega), b2 _ _ (by omega), a3]
  · rw [c2 _ _ (by omega), ← a1, b3]
  · rw [show md.size + 16 = (MonomialTable.push64 (MonomialTable.push64 md a) b).size by omega, c3]

private theorem grow {T : MonomialTable} {n : Nat} (h : TableValid T n) (v : Hex.Mono n)
    (width : Width) (E : ByteArray) (hE : E.size = T.count * n * width.bytes)
    (hEr : ∀ id < T.count, ∀ i < n,
      Native.read E width.bytes ((id * n + i) * width.bytes) = (T.exponent id i).toNat)
    (hfit : ∀ i : Fin n, v[i] < 256 ^ width.bytes)
    (degree mask hash : UInt64) (hd : degree.toNat = ∑ i : Fin n, v[i]) (hm : mask = maskOf v)
    (hh : hash = hashOf T.hashBits v) (coordinate : Nat → UInt64)
    (hc : ∀ i : Fin n, (coordinate i).toNat = v[i]) (fresh : ∀ j < T.count, vec T n j ≠ v)
    (hcount : T.count + 1 ≤ 4294967295) (work : Nat) :
    let T' : MonomialTable :=
      { arity := T.arity
        width := width
        exponents := (List.range' 0 T.arity).foldl (fun b a => Packed.push width b (coordinate a)) E
        metadata := MonomialTable.push64 (MonomialTable.push64
          (MonomialTable.push64 T.metadata degree) mask) hash
        count := T.count + 1
        workspace := T.workspace
        index := T.index.insert T.count hash (fun i => MonomialTable.metaWord T.metadata (3 * i + 2))
        hashBits := T.hashBits
        work := work }
    TableValid T' n ∧ Extends T T' ∧ vec T' n T.count = v := by
  intro T'
  have ha := h.arity
  subst ha
  obtain ⟨x1, x2, x3⟩ := Raw.pushes width coordinate T.arity E
  obtain ⟨m1, m2, m3, m4, m5⟩ := meta3 T.metadata degree mask hash
  have hmd := h.metadata
  -- old identifiers keep their exponents
  have oldExp : ∀ id < T.count, ∀ i < T.arity, (T'.exponent id i).toNat = (T.exponent id i).toNat := by
    intro id hid i hi
    rw [toNat_exponent]
    simp only [T']
    rw [x2 _ _ (by rw [hE]; exact slot_le hid hi), hEr id hid i hi]
  have newExp : ∀ i : Fin T.arity, (T'.exponent T.count i).toNat = v[i] := by
    intro i
    rw [toNat_exponent]
    simp only [T']
    have := x3 i (by omega)
    rw [hE, ← Nat.add_mul] at this
    rw [this, hc i, Nat.mod_eq_of_lt (hfit i)]
  have oldVec : ∀ id < T.count, vec T' T.arity id = vec T T.arity id := by
    intro id hid
    apply Vector.ext; intro i hi
    rw [getElem_vec _ _ _ _ hi, getElem_vec _ _ _ _ hi, oldExp id hid i hi]
  have newVec : vec T' T.arity T.count = v := by
    apply Vector.ext; intro i hi
    rw [getElem_vec _ _ _ _ hi, newExp ⟨i, hi⟩]; rfl
  have oldMeta : ∀ id < T.count, ∀ k < 3,
      Native.read T'.metadata 8 (id * 24 + 8 * k) = Native.read T.metadata 8 (id * 24 + 8 * k) := by
    intro id hid k hk
    exact m2 _ _ (by omega)
  have oldHash : ∀ j < T.count, T.hashAt j = T'.hashAt j := by
    intro j hj
    apply UInt64.toNat_inj.mp
    rw [hashAt_eq, hashAt_eq]
    exact (oldMeta j hj 2 (by omega)).symm
  have newHash : T'.hashAt T.count = hash := by
    apply UInt64.toNat_inj.mp
    rw [hashAt_eq]
    simp only [T']
    rw [← m5, hmd]
  refine ⟨⟨rfl, ?_, ?_, hcount, ?_, ?_, ?_, ?_, ?_⟩, ⟨rfl, by simp [T'], ?_⟩, newVec⟩
  · simp only [T', x1, hE]; ring
  · simp only [T', m1, hmd]; ring
  · intro id hid
    rw [degree_eq]
    by_cases e : id < T.count
    · rw [oldVec id e, ← h.degree id e, degree_eq]
      have := oldMeta id e 0 (by omega)
      simpa using this
    · have : id = T.count := by simp [T'] at hid; omega
      subst this
      rw [newVec, ← hd]
      simp only [T']
      rw [← m3, hmd]
  · intro id hid
    apply UInt64.toNat_inj.mp
    rw [mask_eq]
    by_cases e : id < T.count
    · rw [oldVec id e, ← h.mask id e, mask_eq]
      exact oldMeta id e 1 (by omega)
    · have : id = T.count := by simp [T'] at hid; omega
      subst this
      rw [newVec, ← hm]
      simp only [T']
      rw [← m4, hmd]
  · intro id hid
    by_cases e : id < T.count
    · rw [oldVec id e, ← oldHash id e, h.hash id e]
    · have : id = T.count := by simp [T'] at hid; omega
      subst this
      rw [newVec, newHash, hh]
  · intro a ha' b hb' eq
    simp only [T'] at ha' hb'
    by_cases ea : a < T.count <;> by_cases eb : b < T.count
    · rw [oldVec a ea, oldVec b eb] at eq; exact h.injective a ea b eb eq
    · have : b = T.count := by omega
      subst this; rw [oldVec a ea, newVec] at eq; exact absurd eq (fresh a ea)
    · have : a = T.count := by omega
      subst this; rw [oldVec b eb, newVec] at eq; exact absurd eq.symm (fresh b eb)
    · omega
  · show Index.IndexValid (T.index.insert T.count hash
      (fun i => MonomialTable.metaWord T.metadata (3 * i + 2))) (T.count + 1) T'.hashAt
    have hi : Index.IndexValid T.index T.count T'.hashAt := h.index.congr oldHash
    have := Index.IndexValid.insert hi (by omega) hash
      (fun i => MonomialTable.metaWord T.metadata (3 * i + 2)) oldHash newHash
    exact this
  · intro id hid i hi
    apply UInt64.toNat_inj.mp
    exact oldExp id hid i (by omega)

private theorem widened {T : MonomialTable} {n : Nat} (h : TableValid T n) (width : Width)
    (hw : T.width.bytes ≤ width.bytes) :
    ∃ E, (if (width == T.width) = true then T else T.widen width) =
        { T with width := width, exponents := E } ∧ E.size = T.count * n * width.bytes ∧
      ∀ id < T.count, ∀ i < n,
        Native.read E width.bytes ((id * n + i) * width.bytes) = (T.exponent id i).toNat := by
  have ha := h.arity
  subst ha
  split
  · rename_i e
    have e : width = T.width := by
      revert e; cases width <;> cases T.width <;> intro e <;> first | rfl | exact absurd e (by decide)
    subst e
    exact ⟨T.exponents, rfl, h.exponents, fun id _ i _ => (toNat_exponent T id i).symm⟩
  · obtain ⟨E, h1, h2, h3⟩ := widen_spec T width (fun id _ i _ =>
      Nat.lt_of_lt_of_le (exponent_lt T id i) (Nat.pow_le_pow_right (by decide) hw))
    exact ⟨E, h1, h2, h3⟩

private theorem append_spec {T : MonomialTable} {n : Nat} (h : TableValid T n) (v : Hex.Mono n)
    (width : Width) (hw : T.width.bytes ≤ width.bytes) (hfit : ∀ i : Fin n, v[i] < 256 ^ width.bytes)
    (degree mask hash : UInt64) (hd : degree.toNat = ∑ i : Fin n, v[i]) (hm : mask = maskOf v)
    (hh : hash = hashOf T.hashBits v) (coordinate : Nat → UInt64)
    (hc : ∀ i : Fin n, (coordinate i).toNat = v[i]) (fresh : ∀ j < T.count, vec T n j ≠ v)
    (work maxCount maxBytes maxWork : Nat) :
    let r := MonomialTable.append T width degree mask hash coordinate work maxCount maxBytes maxWork
    (r.table = T ∧ ∃ f, r.result = .error f) ∨
    (r.result = .ok T.count ∧ r.table.count = T.count + 1 ∧ TableValid r.table n ∧ Extends T r.table ∧
      vec r.table n T.count = v ∧ r.table.hashBits = T.hashBits) := by
  intro r
  simp only [r]
  obtain ⟨E, hT1, hE, hEr⟩ := widened h width hw
  unfold MonomialTable.append
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, hT1]
  generalize (if (width != T.width) = true then T.exponents.size else 0) = extra
  generalize (if (width != T.width) = true then T.count * T.arity else 0) = extraWork
  split
  · exact Or.inl ⟨rfl, _, rfl⟩
  split
  · exact Or.inl ⟨rfl, _, rfl⟩
  rename_i hcount
  split
  · exact Or.inl ⟨rfl, _, rfl⟩
  split
  · exact Or.inl ⟨rfl, _, rfl⟩
  split
  · exact Or.inl ⟨rfl, _, rfl⟩
  obtain ⟨g1, g2, g3⟩ := grow h v width E hE hEr hfit degree mask hash hd hm hh coordinate hc fresh
    (by omega) (work + T.arity + T.index.work T.count + extraWork)
  exact Or.inr ⟨rfl, rfl, g1, g2, g3, rfl⟩

/-! Degree, mask and hash as coordinate recursions. -/

theorem rawSum_congr {f g : Nat → Nat} {k : Nat} (h : ∀ i < k, f i = g i) : rawSum f k = rawSum g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rawSum, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem rawMask_congr {f g : Nat → Nat} {k : Nat} (h : ∀ i < k, f i = g i) : rawMask f k = rawMask g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rawMask, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem rawHash_congr {f g : Nat → Nat} {k : Nat} (h : ∀ i < k, f i = g i) : rawHash f k = rawHash g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rawHash, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem rawSum_eq_sum (f : Nat → Nat) (k : Nat) : rawSum f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rawSum, ih, Finset.sum_range_succ]

theorem sum_eq_rawSum {n : Nat} (v : Hex.Mono n) : ∑ i : Fin n, v[i] = rawSum (coord v) n := by
  rw [rawSum_eq_sum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp [coord]

private theorem foldl_range_mask (f : Nat → Nat) (k : Nat) :
    (List.range k).foldl (fun mask i => if f i ≠ 0 then mask ||| ((1 : UInt64) <<< (i % 64).toUInt64)
      else mask) 0 = rawMask f k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ih]; rfl

theorem maskOf_eq {n : Nat} (v : Hex.Mono n) : maskOf v = rawMask (coord v) n := by
  unfold maskOf
  rw [← foldl_range_mask]
  have : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [this, List.foldl_map]
  congr 1
  funext mask i
  simp [coord]

/-! Loop cursors over `[:n]`. -/

theorem cursor_cur {n : Nat} {pref suff : List Nat} {cur : Nat}
    (h : [:n].toList = pref ++ cur :: suff) : cur = pref.length ∧ pref.length < n := by
  simp only [Std.Legacy.Range.toList, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
  have hl := congrArg List.length h
  simp only [List.length_range', List.length_append, List.length_cons] at hl
  have hg : (List.range' 0 n)[pref.length]'(by simp; omega) = (pref ++ cur :: suff)[pref.length]'(by simp) := by
    simp only [h]
  simp at hg
  exact ⟨hg.symm, by omega⟩

theorem cursor_full (n : Nat) : ([:n].toList).length = n := by
  simp [Std.Legacy.Range.toList]

open Std.Do in
set_option linter.deprecated.syntax false in
private theorem equal_triple (T : MonomialTable) (id : Nat) (values : Array UInt64) :
    Std.Do.Triple (m := Id) (T.equal id values) ⌜True⌝
      (PostCond.noThrow fun r => ⌜r = true ↔ ∀ i < T.arity, T.exponent id i = values[i]!⌝) := by
  unfold MonomialTable.equal
  dsimp only [Id.run]
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜r = false ∧ ∃ i < T.arity, T.exponent id i ≠ values[i]!⌝)
      (onContinue := fun cursor _ => ⌜∀ i < cursor.prefix.length, T.exponent id i = values[i]!⌝)
  case vc1 =>
    rename_i pref cur suff hl b hne _
    obtain ⟨hc, hlt⟩ := cursor_cur hl
    exact Or.inr ⟨false, rfl, trivial, rfl, cur, by omega, by simpa using hne⟩
  case vc2 =>
    rename_i pref cur suff hl b hne hinv
    obtain ⟨hc, hlt⟩ := cursor_cur hl
    rcases hinv with ⟨_, hinv⟩ | ⟨_, _, h, _⟩
    · refine Or.inl ⟨trivial, fun i hi => ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      by_cases e : i < pref.length
      · exact hinv i e
      · have : i = cur := by omega
        subst this; simpa using hne
    · simp at h
  case vc3 => exact Or.inl ⟨trivial, fun i hi => by simp at hi⟩
  case vc4 =>
    rename_i r a hr hinv
    rcases hinv with ⟨h, _⟩ | ⟨a', h, _, ha, i, hi, hne⟩
    · simp [h] at hr
    · rw [hr] at h; cases h; subst ha
      simp only [Bool.false_eq_true, false_iff, not_forall]
      exact ⟨i, hi, hne⟩
  case vc5 =>
    rename_i r hr hinv
    rcases hinv with ⟨_, h⟩ | ⟨a', h, _⟩
    · simp only [true_iff]; intro i hi; exact h i (by rw [cursor_full]; exact hi)
    · simp [hr] at h

private theorem equal_iff (T : MonomialTable) (id : Nat) (values : Array UInt64) :
    T.equal id values = true ↔ ∀ i < T.arity, T.exponent id i = values[i]! :=
  equal_triple T id values True.intro

/-! Interning. -/

theorem TableValid.with_work {T : MonomialTable} {n : Nat} (h : TableValid T n) (w : Nat) :
    TableValid { T with work := w } n := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩

theorem TableValid.with_workspace {T : MonomialTable} {n : Nat} (h : TableValid T n) (w : ByteArray) :
    TableValid { T with workspace := w } n := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩

/-- The outcome contract of `MonomialTable.internOwned` on a valid table. A
failure returns the input table unchanged. A success returns the identifier of
`values`, an existing one whenever `values` was already interned. -/
def Interned (T : MonomialTable) (n : Nat) (values : Array UInt64) (r : InternResult) : Prop :=
  match r.result with
  | .ok id => values.size = n ∧ id < r.table.count ∧ vec r.table n id = ofValues n values ∧
      r.table.count ≤ T.count + 1 ∧ TableValid r.table n ∧ Extends T r.table ∧
      r.table.hashBits = T.hashBits ∧
      ∀ id0 < T.count, vec T n id0 = ofValues n values → id = id0 ∧ r.table.count = T.count
  | .error _ => r.table = T

/-- Invariant of the coordinate scan of `internOwned` after `k` coordinates. -/
private def ScanInv (T : MonomialTable) (values : Array UInt64) (k : Nat) (w : Width) (d : Nat)
    (m h : UInt64) : Prop :=
  T.width.bytes ≤ w.bytes ∧ (∀ i < k, (values[i]!).toNat < 256 ^ w.bytes) ∧
    (∀ i < k, (values[i]!).toNat ≤ 4294967295) ∧ d = rawSum (fun i => (values[i]!).toNat) k ∧
    m = rawMask (fun i => (values[i]!).toNat) k ∧ h = rawHash (fun i => (values[i]!).toNat) k

private theorem le_of_not_gt32 {x : UInt64} (h : ¬ x > 4294967295) : x.toNat ≤ 4294967295 := by
  rw [GT.gt, UInt64.lt_iff_toNat_lt] at h; simpa using h

private theorem le_of_not_gt16 {x : UInt64} (h : ¬ x > 65535) : x.toNat ≤ 65535 := by
  rw [GT.gt, UInt64.lt_iff_toNat_lt] at h; simpa using h

private theorem le_of_not_gt8 {x : UInt64} (h : ¬ x > 255) : x.toNat ≤ 255 := by
  rw [GT.gt, UInt64.lt_iff_toNat_lt] at h; simpa using h

private theorem scan_step {T : MonomialTable} {values : Array UInt64} {k : Nat} {w w' : Width}
    {d : Nat} {m h : UInt64} (hinv : ScanInv T values k w d m h) (hww : w.bytes ≤ w'.bytes)
    (hfit : (values[k]!).toNat < 256 ^ w'.bytes) (hb : ¬ values[k]! > 4294967295) {m' : UInt64}
    (hm : m' = if (values[k]!).toNat ≠ 0 then m ||| ((1 : UInt64) <<< (k % 64).toUInt64) else m) :
    ScanInv T values (k + 1) w' (d + (values[k]!).toNat) m'
      (h + values[k]! * Native.Monomial.hashWeight k) := by
  obtain ⟨a, b, c, e, f, g⟩ := hinv
  have hb' := le_of_not_gt32 hb
  refine ⟨Nat.le_trans a hww, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
  · by_cases e : i < k
    · exact Nat.lt_of_lt_of_le (b i e) (Nat.pow_le_pow_right (by decide) hww)
    · have : i = k := by omega
      subst this; exact hfit
  · by_cases e : i < k
    · exact c i e
    · have : i = k := by omega
      subst this; exact hb'
  · rw [e]; rfl
  · rw [hm, f]; rfl
  · rw [g]; simp only [rawHash, UInt64.ofNat_toNat, Nat.toUInt64_eq]

private theorem fit_u32 {x : UInt64} (h : ¬ x > 4294967295) : x.toNat < 256 ^ Width.u32.bytes := by
  have := le_of_not_gt32 h
  simp only [Width.bytes, Nat.reducePow]; omega

private theorem fit_u16 {x : UInt64} (h : ¬ x > 65535) : x.toNat < 256 ^ Width.u16.bytes := by
  have := le_of_not_gt16 h
  simp only [Width.bytes, Nat.reducePow]; omega

private theorem fit_same {x : UInt64} {w : Width} (h1 : ¬ x > 65535)
    (h2 : ¬ (decide (x > 255) && w == Width.u8) = true) : x.toNat < 256 ^ w.bytes := by
  have := le_of_not_gt16 h1
  cases w
  · have : ¬ x > 255 := fun hx => h2 (by rw [decide_eq_true hx]; rfl)
    have := le_of_not_gt8 this
    simp only [Width.bytes, Nat.reducePow]; omega
  · simp only [Width.bytes, Nat.reducePow]; omega
  · simp only [Width.bytes, Nat.reducePow]; omega

private theorem le_u32 (w : Width) : w.bytes ≤ Width.u32.bytes := by cases w <;> decide

private theorem le_u16 {x : UInt64} {w : Width} (h : (decide (x > 255) && w == Width.u8) = true) :
    w.bytes ≤ Width.u16.bytes := by
  cases w
  · decide
  · decide
  · rw [show (Width.u32 == Width.u8) = false from rfl, Bool.and_false] at h
    exact absurd h (by decide)

private theorem mask_on {x m s : UInt64} (h : (x != 0) = true) :
    (m ||| s) = if x.toNat ≠ 0 then m ||| s else m := by
  have hx : x ≠ 0 := by simpa using h
  have : x.toNat ≠ 0 := fun e => hx (UInt64.toNat_inj.mp (by simp [e]))
  simp [this]

private theorem mask_off {x m s : UInt64} (h : ¬ (x != 0) = true) :
    m = if x.toNat ≠ 0 then m ||| s else m := by
  have : x = 0 := by simpa using h
  simp [this]

private theorem scan_cursor {values : Array UInt64} {pref suff : List Nat} {cur : Nat}
    (hl : [:values.size].toList = pref ++ cur :: suff) : cur = pref.length ∧
      (pref ++ [cur]).length = pref.length + 1 := by
  exact ⟨(cursor_cur hl).1, by simp⟩

private theorem getElem_ofValues (n : Nat) (values : Array UInt64) (i : Nat) (hi : i < n) :
    (ofValues n values)[i] = (values[i]!).toNat := by
  simp [ofValues]

private theorem vec_eq_iff {T : MonomialTable} {n id : Nat} {values : Array UInt64} :
    vec T n id = ofValues n values ↔ ∀ i < n, T.exponent id i = values[i]! := by
  constructor
  · intro h i hi
    have := congrArg (fun v : Hex.Mono n => v[i]) h
    simp only [getElem_vec _ _ _ _ hi, getElem_ofValues _ _ _ hi] at this
    exact UInt64.toNat_inj.mp this
  · intro h
    apply Vector.ext; intro i hi
    rw [getElem_vec _ _ _ _ hi, getElem_ofValues _ _ _ hi, h i hi]

/-- The hash accumulated by the scan, reduced, is the hash of the request. -/
private theorem key_eq {n : Nat} {values : Array UInt64} (hs : values.size = n) (bits : Nat) :
    reduceHash bits (rawHash (fun i => (values[i]!).toNat) values.size) =
      hashOf bits (ofValues n values) := by
  unfold hashOf; congr 1; subst hs
  exact rawHash_congr fun i hi => (coord_ofValues _ _ i hi).symm

/-- Slot `d` of the probe sequence of a hash. -/
abbrev probeAt (T : MonomialTable) (key : UInt64) (d : Nat) : Nat :=
  Index.probe T.index.capacity (Index.bucket key T.index.capacity) d

/-- The first `i` slots of the probe sequence of `v` hold identifiers other than `v`. -/
def Passed (T : MonomialTable) (n : Nat) (v : Hex.Mono n) (i : Nat) : Prop :=
  ∀ d < i, T.index.entry (probeAt T (hashOf T.hashBits v) d) ≠ 0 ∧
    vec T n (T.index.entry (probeAt T (hashOf T.hashBits v) d) - 1) ≠ v

theorem Passed.zero (T : MonomialTable) (n : Nat) (v : Hex.Mono n) : Passed T n v 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem Passed.succ {T : MonomialTable} {n : Nat} {v : Hex.Mono n} {i : Nat} (hp : Passed T n v i)
    (h0 : T.index.entry (probeAt T (hashOf T.hashBits v) i) ≠ 0)
    (hne : vec T n (T.index.entry (probeAt T (hashOf T.hashBits v) i) - 1) ≠ v) : Passed T n v (i + 1) :=
  fun d hd => by
    rcases Nat.lt_or_ge d i with l | l
    · exact hp d l
    · obtain rfl : d = i := by omega
      exact ⟨h0, hne⟩

/-- A probe that reaches an empty slot leaves no identifier equal to the request. -/
theorem Passed.fresh {T : MonomialTable} {n : Nat} (h : TableValid T n) {v : Hex.Mono n} {i : Nat}
    (hp : Passed T n v i) (h0 : T.index.entry (probeAt T (hashOf T.hashBits v) i) = 0) :
    ∀ j < T.count, vec T n j ≠ v := by
  intro j hj e
  obtain ⟨d, hd, hj'⟩ := h.index.absent h0 j hj (by rw [h.hash j hj, e])
  have := (hp d hd).2
  rw [hj', Nat.add_sub_cancel] at this
  exact this e

/-- The probe sequence of a request starts at the home slot. -/
theorem home_probe (T : MonomialTable) (key : UInt64) : T.index.home key = probeAt T key 0 :=
  Index.home_eq _ _

/-- An occupied slot whose tag is not the request's holds another identifier. -/
theorem vec_ne_of_tag {T : MonomialTable} {n : Nat} (h : TableValid T n) {v : Hex.Mono n} {pos : Nat}
    (h0 : T.index.entry pos ≠ 0) (ht : T.index.tagAt pos ≠ MonomialIndex.tag (hashOf T.hashBits v)) :
    vec T n (T.index.entry pos - 1) ≠ v := by
  intro e
  apply ht
  rw [h.index.tag_eq h0, h.hash _ (h.index.lt h0), e]

/-- A slot identifier read during a probe is a valid identifier. -/
theorem entry_lt {T : MonomialTable} {n : Nat} (h : TableValid T n) {pos : Nat}
    (h0 : T.index.entry pos ≠ 0) : T.index.entry pos - 1 < T.count :=
  h.index.lt h0

/-- The identifier word of a slot, as read by `Native.Monomial.searchPortable`. -/
theorem read_entry (T : MonomialTable) {pos : Nat} (hp : pos < T.index.capacity) :
    Native.read T.index.slots 4 (pos * 8) = T.index.entry pos := by
  rw [Index.entry_eq _ hp, Index.word, Raw.toNat_read]
  congr 1
  simp only [Width.bytes]; omega

/-- The tag word of a slot, as read by `Native.Monomial.searchPortable`. -/
theorem read_tag (T : MonomialTable) (pos : Nat) :
    (Native.read T.index.slots 4 (pos * 8 + 4)).toUInt64 = T.index.tagAt pos := by
  unfold MonomialIndex.tagAt
  have e := Raw.toNat_read .u32 T.index.slots (2 * pos + 1)
  simp only [Width.bytes] at e
  rw [show pos * 8 + 4 = (2 * pos + 1) * 4 by omega, ← e]
  simp

/-- A probe for `key` at slot `pos` after `i` steps, having passed only occupied slots. -/
def Walk (T : MonomialTable) (key : UInt64) (pos i : Nat) : Prop :=
  pos = probeAt T key i ∧ ∀ d < i, T.index.entry (probeAt T key d) ≠ 0

theorem Walk.start (T : MonomialTable) (key : UInt64) : Walk T key (T.index.home key) 0 :=
  ⟨home_probe T key, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- One probe step past an occupied slot. -/
theorem Walk.next {T : MonomialTable} {key : UInt64} {pos i : Nat} (hw : Walk T key pos i)
    (h0 : T.index.entry pos ≠ 0) : Walk T key (T.index.succ pos) (i + 1) := by
  refine ⟨by rw [hw.1]; exact Index.succ_probe _ _ _, fun d hd => ?_⟩
  rcases Nat.lt_or_ge d i with l | l
  · exact hw.2 d l
  · obtain rfl : d = i := by omega
    rw [← hw.1]; exact h0

/-- A probe passes at most `count` occupied slots. -/
theorem Walk.le {T : MonomialTable} {n : Nat} (h : TableValid T n) {key : UInt64} {pos i : Nat}
    (hw : Walk T key pos i) : i ≤ T.count := by
  have := h.index.steps_le (start := Index.bucket key T.index.capacity) (i := min i (T.count + 1))
    (Nat.min_le_right _ _) (fun d hd => hw.2 d (by omega))
  omega

/-- After `count` occupied slots a probe reaches an empty slot. -/
theorem Walk.done {T : MonomialTable} {n : Nat} (h : TableValid T n) {key : UInt64} {pos : Nat}
    (hw : Walk T key pos T.count) : T.index.entry pos = 0 := by
  by_contra h0
  have := (hw.next h0).le h
  omega

/-- A probe slot lies below the capacity of a nonempty index. -/
theorem Walk.slot {T : MonomialTable} {n : Nat} (h : TableValid T n) {key : UInt64} {pos i : Nat}
    (hw : Walk T key pos i) (hc : 0 < T.count) : pos < T.index.capacity := by
  have := (h.index.capacity hc).1
  rw [hw.1]; exact Index.probe_lt _ _ (by omega)

/-- Probe slots fit in a machine word. -/
theorem Walk.lt {T : MonomialTable} {n : Nat} (h : TableValid T n) {key : UInt64} {pos i : Nat}
    (hw : Walk T key pos i) : pos < 2 ^ 64 := by
  have hb := h.index.bounded
  have hc := h.count
  by_cases c : 0 < T.count
  · have := hw.slot h c; omega
  · have hi := hw.le h
    have e : T.index.capacity = 0 := h.index.empty (by omega)
    rw [hw.1, probeAt, e, Index.probe_empty, Index.bucket_zero]; omega

/-- A hit returns the table with only its work counter changed. -/
private theorem interned_hit {T : MonomialTable} {n : Nat} (h : TableValid T n) {values : Array UInt64}
    (hs : values.size = n) {r : InternResult} {id : Nat} (hr : r.result = .ok id)
    (ht : r.table = { T with work := r.table.work }) (hid : id < T.count)
    (hv : vec T n id = ofValues n values) : Interned T n values r := by
  unfold Interned; rw [hr]; dsimp only
  have hv' : vec r.table n = vec T n := by rw [ht]; rfl
  rw [ht]
  refine ⟨hs, hid, hv, Nat.le_succ _, TableValid.with_work h _, ⟨rfl, Nat.le_refl _, fun _ _ _ _ => rfl⟩, rfl,
    fun id0 h0 e => ⟨h.injective id hid id0 h0 (hv.trans e.symm), rfl⟩⟩

private theorem interned_error {T : MonomialTable} {n : Nat} {values : Array UInt64} {r : InternResult}
    (ht : r.table = T) {e : MonomialFailure} (hr : r.result = .error e) : Interned T n values r := by
  unfold Interned; rw [hr]; exact ht

private theorem interned_post {T : MonomialTable} {n : Nat} (h : TableValid T n) {values : Array UInt64}
    (hs : values.size = n) {a : InternResult}
    (ha : (a.table = T ∧ ∃ e, a.result = Except.error e) ∨ ∃ id, a.result = Except.ok id ∧
      a.table = { T with work := a.table.work } ∧ id < T.count ∧ vec T n id = ofValues n values) :
    Interned T n values a := by
  rcases ha with ⟨ht, e, he⟩ | ⟨id, hr, ht, hid, hv⟩
  · exact interned_error ht he
  · exact interned_hit h hs hr ht hid hv

/-- A miss appends the request. -/
private theorem interned_append {T : MonomialTable} {n : Nat} (h : TableValid T n)
    {values : Array UInt64} (hs : values.size = n) {w : Width} {d : Nat} {m hash : UInt64}
    (hinv : ScanInv T values values.size w d m hash) (hd : ¬ d ≥ 2 ^ 64)
    (fresh : ∀ j < T.count, vec T n j ≠ ofValues n values) {key : UInt64}
    (hk : key = reduceHash T.hashBits hash) (work maxCount maxBytes maxWork : Nat) :
    Interned T n values (T.append w d.toUInt64 m key (fun i => values[i]!)
      work maxCount maxBytes maxWork) := by
  subst hk
  obtain ⟨hw, hfit, -, hd', hm, hh⟩ := hinv
  have hfit' : ∀ i : Fin n, (ofValues n values)[i] < 256 ^ w.bytes := fun i => by
    rw [Fin.getElem_fin, getElem_ofValues _ _ _ i.2]; exact hfit i (by omega)
  have hdeg : d.toUInt64.toNat = ∑ i : Fin n, (ofValues n values)[i] := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), sum_eq_rawSum, hd']
    subst hs
    exact rawSum_congr fun i hi => (coord_ofValues _ _ i hi).symm
  have hmask : m = maskOf (ofValues n values) := by
    rw [maskOf_eq, hm]; subst hs
    exact rawMask_congr fun i hi => (coord_ofValues _ _ i hi).symm
  have hkey : reduceHash T.hashBits hash = hashOf T.hashBits (ofValues n values) := by
    rw [hh]; exact key_eq hs _
  rcases append_spec h (ofValues n values) w hw hfit' d.toUInt64 m _ hdeg hmask hkey
      (fun i => values[i]!) (fun i => (getElem_ofValues _ _ _ i.2).symm) fresh work maxCount
      maxBytes maxWork with ⟨ht, e, he⟩ | ⟨hr, hc, hv, hx, hvec, hb⟩
  · exact interned_error ht he
  · unfold Interned; rw [hr]; dsimp only
    refine ⟨hs, by omega, hvec, by omega, hv, hx, hb, fun id0 h0 e => absurd e (fresh id0 h0)⟩

private theorem scan_done {T : MonomialTable} {values : Array UInt64} {r : Option InternResult × Width × ℕ × UInt64 × UInt64}
    (hnone : r.1 = none)
    (h : r.1 = none ∧ ScanInv T values [:values.size].toList.length r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∨
      ∃ a, r.1 = some a ∧ True ∧ a.table = T ∧ ∃ e, a.result = Except.error e) :
    ScanInv T values values.size r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 := by
  rcases h with ⟨_, h⟩ | ⟨a, ha, _⟩
  · simpa using h
  · simp [hnone] at ha

private theorem size_eq {T : MonomialTable} {n : Nat} (hT : TableValid T n) {values : Array UInt64}
    (h : ¬(values.size != T.arity) = true) : values.size = n := by
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h; rw [h, hT.arity]

private theorem key_lt {T : MonomialTable} {n : Nat} {values : Array UInt64} {w : Width} {d : Nat}
    {m hash : UInt64} (hb : T.hashBits < 64) (hs : values.size = n)
    (hS : ScanInv T values values.size w d m hash) :
    (hash &&& (1 : UInt64) <<< T.hashBits.toUInt64 - 1) = hashOf T.hashBits (ofValues n values) := by
  rw [← key_eq hs, ← hS.2.2.2.2.2]; simp [reduceHash, hb]

private theorem key_ge {T : MonomialTable} {n : Nat} {values : Array UInt64} {w : Width} {d : Nat}
    {m hash : UInt64} (hb : ¬ T.hashBits < 64) (hs : values.size = n)
    (hS : ScanInv T values values.size w d m hash) : hash = hashOf T.hashBits (ofValues n values) := by
  rw [← key_eq hs, ← hS.2.2.2.2.2]; simp [reduceHash, hb]

private theorem vec_ne_of_hash {T : MonomialTable} {n : Nat} (hT : TableValid T n) {values : Array UInt64}
    {id : Nat} {key : UInt64} (hkey : key = hashOf T.hashBits (ofValues n values))
    (hid : ¬ id ≥ T.count) (h : (T.hashAt id != key) = true) : vec T n id ≠ ofValues n values := by
  intro e
  rw [hT.hash id (by omega), e, ← hkey] at h; simp at h

private theorem vec_ne_of_equal {T : MonomialTable} {n : Nat} (hT : TableValid T n)
    {values : Array UInt64} {id : Nat} (h : ¬ T.equal id values = true) :
    vec T n id ≠ ofValues n values := fun e =>
  h ((equal_iff T id values).mpr fun i hi => vec_eq_iff.mp e i (hT.arity ▸ hi))

private theorem vec_of_equal {T : MonomialTable} {n : Nat} (hT : TableValid T n)
    {values : Array UInt64} {id : Nat} (h : T.equal id values = true) :
    vec T n id = ofValues n values :=
  vec_eq_iff.mpr fun i hi => (equal_iff T id values).mp h i (hT.arity ▸ hi)

open Std.Do in
set_option linter.deprecated.syntax false in
set_option maxHeartbeats 1000000 in
private theorem intern_triple (T : MonomialTable) (n : Nat) (values : Array UInt64)
    (maxCount maxBytes maxWork : Nat) :
    Std.Do.Triple (m := Id) (T.internOwned values maxCount maxBytes maxWork) ⌜TableValid T n⌝
      (PostCond.noThrow fun r => ⌜Interned T n values r⌝) := by
  unfold MonomialTable.internOwned
  dsimp only [Id.run]
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜r.table = T ∧ ∃ e, r.result = .error e⌝)
      (onContinue := fun cursor b => ⌜ScanInv T values cursor.prefix.length b.1 b.2.1 b.2.2.1 b.2.2.2⌝)
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜(r.table = T ∧ ∃ e, r.result = .error e) ∨ (∃ id, r.result = .ok id ∧
        r.table = { T with work := r.table.work } ∧ id < T.count ∧ vec T n id = ofValues n values)⌝)
      (onContinue := fun _ b => ⌜∃ i, b.2.1 = probeAt T (hashOf T.hashBits (ofValues n values)) i ∧
        b.2.2 = T.index.entry b.2.1 ∧ Passed T n (ofValues n values) i⌝)
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜(r.table = T ∧ ∃ e, r.result = .error e) ∨ (∃ id, r.result = .ok id ∧
        r.table = { T with work := r.table.work } ∧ id < T.count ∧ vec T n id = ofValues n values)⌝)
      (onContinue := fun _ b => ⌜∃ i, b.2.1 = probeAt T (hashOf T.hashBits (ofValues n values)) i ∧
        b.2.2 = T.index.entry b.2.1 ∧ Passed T n (ofValues n values) i⌝)
  case vc6 =>
    rename_i pref cur suff hl b hx h65 hnz hinv
    obtain ⟨hc, hlen⟩ := scan_cursor hl
    subst hc
    rcases hinv with ⟨_, hinv⟩ | ⟨_, _, hnil, _⟩
    · rw [hlen]; exact Or.inl ⟨trivial, scan_step hinv (le_u32 _) (fit_u32 hx) hx (mask_on hnz)⟩
    · simp at hnil
  case vc7 =>
    rename_i pref cur suff hl b hx h65 hnz hinv
    obtain ⟨hc, hlen⟩ := scan_cursor hl
    subst hc
    rcases hinv with ⟨_, hinv⟩ | ⟨_, _, hnil, _⟩
    · rw [hlen]; exact Or.inl ⟨trivial, scan_step hinv (le_u32 _) (fit_u32 hx) hx (mask_off hnz)⟩
    · simp at hnil
  case vc8 =>
    rename_i pref cur suff hl b hx h65 hw hnz hinv
    obtain ⟨hc, hlen⟩ := scan_cursor hl
    subst hc
    rcases hinv with ⟨_, hinv⟩ | ⟨_, _, hnil, _⟩
    · rw [hlen]; exact Or.inl ⟨trivial, scan_step hinv (le_u16 hw) (fit_u16 h65) hx (mask_on hnz)⟩
    · simp at hnil
  case vc9 =>
    rename_i pref cur suff hl b hx h65 hw hnz hinv
    obtain ⟨hc, hlen⟩ := scan_cursor hl
    subst hc
    rcases hinv with ⟨_, hinv⟩ | ⟨_, _, hnil, _⟩
    · rw [hlen]; exact Or.inl ⟨trivial, scan_step hinv (le_u16 hw) (fit_u16 h65) hx (mask_off hnz)⟩
    · simp at hnil
  case vc10 =>
    rename_i pref cur suff hl b hx h65 hw hnz hinv
    obtain ⟨hc, hlen⟩ := scan_cursor hl
    subst hc
    rcases hinv with ⟨_, hinv⟩ | ⟨_, _, hnil, _⟩
    · rw [hlen]; exact Or.inl ⟨trivial, scan_step hinv (Nat.le_refl _) (fit_same h65 hw) hx (mask_on hnz)⟩
    · simp at hnil
  case vc11 =>
    rename_i pref cur suff hl b hx h65 hw hnz hinv
    obtain ⟨hc, hlen⟩ := scan_cursor hl
    subst hc
    rcases hinv with ⟨_, hinv⟩ | ⟨_, _, hnil, _⟩
    · rw [hlen]; exact Or.inl ⟨trivial, scan_step hinv (Nat.le_refl _) (fit_same h65 hw) hx (mask_off hnz)⟩
    · simp at hnil
  case vc12 =>
    exact Or.inl ⟨trivial, Nat.le_refl _, fun i hi => by simp at hi, fun i hi => by simp at hi, rfl, rfl, rfl⟩
  case vc13 =>
    rename_i r a hr h
    rcases h with ⟨hn, _⟩ | ⟨a', ha, _, ht, e, he⟩
    · simp [hn] at hr
    · rw [hr] at ha; cases ha; exact interned_error ht he
  case vc15 | vc27 =>
    rename_i pref cur suff hl b hz hinv hscan
    rcases hinv with ⟨_, hI⟩ | ⟨a, _, hnil, _⟩
    · exact Or.inl ⟨trivial, hI⟩
    · simp at hnil
  case vc16 | vc17 | vc19 | vc28 | vc29 | vc31 =>
    exact Or.inr ⟨_, rfl, trivial, Or.inl ⟨rfl, _, rfl⟩⟩
  case vc18 | vc30 =>
    rename_i hsize _ _ _ hT r hn hd hb pref cur suff hl b h0 hw hlt hhash hinv hscan
    have hs := size_eq hT hsize
    have hS := scan_done hn hscan
    rcases hinv with ⟨_, i, hp, h2, h3⟩ | ⟨a, _, hnil, _⟩
    · have hkey := (by first | exact key_lt hb hs hS | exact key_ge hb hs hS :
        _ = hashOf T.hashBits (ofValues n values))
      have h0' : T.index.entry (probeAt T (hashOf T.hashBits (ofValues n values)) i) ≠ 0 := by
        rw [← hp, ← h2]; simpa using h0
      have ht : T.index.tagAt (probeAt T (hashOf T.hashBits (ofValues n values)) i) ≠
          MonomialIndex.tag (hashOf T.hashBits (ofValues n values)) := by
        have := hhash; rw [hkey, hp] at this; simpa using this
      refine Or.inl ⟨trivial, i + 1, ?_, trivial, h3.succ h0' (vec_ne_of_tag hT h0' ht)⟩
      rw [hp]; exact Index.succ_probe _ _ _
    · simp at hnil
  case vc21 | vc33 =>
    rename_i hsize _ _ _ hT r hn hd hb pref cur suff hl b h0 hw hlt hhash hw2 hlt2 heq hinv hscan
    exact Or.inr ⟨_, rfl, trivial, Or.inr ⟨_, rfl, rfl, by omega, vec_of_equal hT heq⟩⟩
  case vc22 | vc34 =>
    rename_i hsize _ _ _ hT r hn hd hb pref cur suff hl b h0 hw hlt hhash hw2 hlt2 heq hinv hscan
    rcases hinv with ⟨_, i, hp, h2, h3⟩ | ⟨a, _, hnil, _⟩
    · have h0' : T.index.entry (probeAt T (hashOf T.hashBits (ofValues n values)) i) ≠ 0 := by
        rw [← hp, ← h2]; simpa using h0
      have hne := vec_ne_of_equal hT heq
      rw [h2, hp] at hne
      refine Or.inl ⟨trivial, i + 1, ?_, trivial, h3.succ h0' hne⟩
      rw [hp]; exact Index.succ_probe _ _ _
    · simp at hnil
  case vc23 | vc35 =>
    rename_i hsize _ _ _ hT r hn hd hb hscan
    have hs := size_eq hT hsize
    have hS := scan_done hn hscan
    have hkey := (by first | exact key_lt hb hs hS | exact key_ge hb hs hS :
      _ = hashOf T.hashBits (ofValues n values))
    exact Or.inl ⟨trivial, 0, by rw [home_probe, hkey], trivial, Passed.zero _ _ _⟩
  case vc24 | vc36 =>
    rename_i hsize _ _ _ hT r hn hd hb r' a hr hscan hinv
    have hs := size_eq hT hsize
    rcases hinv with ⟨hn', _⟩ | ⟨a', ha, _, hpost⟩
    · simp [hn'] at hr
    · rw [hr] at ha; cases ha; exact interned_post hT hs hpost
  case vc26 | vc38 =>
    rename_i hsize _ _ _ hT r hn hd hb r' hn' h0 hscan hinv
    have hs := size_eq hT hsize
    have hS := scan_done hn hscan
    rcases hinv with ⟨_, i, hp, h2, h3⟩ | ⟨a, ha, _⟩
    · exact interned_append hT hs hS hd (h3.fresh hT (by rw [← hp, ← h2]; simpa using h0))
        (by simp [reduceHash, hb]) _ _ _ _
    · simp [hn'] at ha
  case vc5 => exact Or.inr ⟨_, rfl, trivial, rfl, _, rfl⟩

/-- `MonomialTable.internOwned` on a valid table meets the interning contract. -/
theorem intern_spec {T : MonomialTable} {n : Nat} (h : TableValid T n) (values : Array UInt64)
    (maxCount maxBytes maxWork : Nat) :
    Interned T n values (T.internOwned values maxCount maxBytes maxWork) :=
  intern_triple T n values maxCount maxBytes maxWork h

/-- A successful intern returns the identifier of `values` in a valid extension
of the table, reusing an existing identifier whenever one has the same exponents. -/
theorem intern_ok {T T' : MonomialTable} {n : Nat} (h : TableValid T n) {values : Array UInt64}
    {maxCount maxBytes maxWork id : Nat}
    (hr : T.internOwned values maxCount maxBytes maxWork = ⟨.ok id, T'⟩) :
    values.size = n ∧ id < T'.count ∧ vec T' n id = ofValues n values ∧ T'.count ≤ T.count + 1 ∧
      TableValid T' n ∧ Extends T T' ∧ T'.hashBits = T.hashBits ∧
      ∀ id0 < T.count, vec T n id0 = ofValues n values → id = id0 ∧ T'.count = T.count := by
  have := intern_spec h values maxCount maxBytes maxWork
  rw [hr] at this; exact this

/-- A failed intern returns the input table unchanged. -/
theorem intern_error {T T' : MonomialTable} {n : Nat} (h : TableValid T n) {values : Array UInt64}
    {maxCount maxBytes maxWork : Nat} {e : MonomialFailure}
    (hr : T.internOwned values maxCount maxBytes maxWork = ⟨.error e, T'⟩) : T' = T := by
  have := intern_spec h values maxCount maxBytes maxWork
  rw [hr] at this; exact this

/-- Whatever its outcome, `internOwned` returns a valid extension of a valid table. -/
theorem intern_table {T : MonomialTable} {n : Nat} (h : TableValid T n) (values : Array UInt64)
    (maxCount maxBytes maxWork : Nat) :
    TableValid (T.internOwned values maxCount maxBytes maxWork).table n ∧
      Extends T (T.internOwned values maxCount maxBytes maxWork).table ∧
      (T.internOwned values maxCount maxBytes maxWork).table.count ≤ T.count + 1 := by
  have := intern_spec h values maxCount maxBytes maxWork
  generalize T.internOwned values maxCount maxBytes maxWork = r at this ⊢
  unfold Interned at this
  split at this
  · obtain ⟨-, -, -, hc, hv, hx, -⟩ := this; exact ⟨hv, hx, hc⟩
  · subst this; exact ⟨h, Extends.refl _, Nat.le_succ _⟩

/-- info: 'HexGroebnerTheory.Refines.Table.intern_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms intern_spec

end Table

end HexGroebnerTheory.Refines
