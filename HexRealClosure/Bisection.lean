/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.Deflation
public import HexSturm

public section

/-!
# Bisection cuts of Sturm-prepared intervals

A cut at a point classifies as `Mode.regular` when the polynomial is nonzero there and as
`Mode.root` when it vanishes there, in which case the linear factor is removed by `deflate?`
(`Mode.read?`); `Mode.head` is the polynomial used afterwards. `Split` holds the two
`Sturm.PreparedDomain`s on either side of the cut, both prepared for that head. `split?` cuts
only at a strictly interior point, and `splitPrepared?` cuts an existing prepared domain, reusing
its Sturm sequence for a regular cut (`splitPrepared?_eq` shows the results agree).
`split?_isSome` characterizes success, and `bisect?` cuts a finite interval at its `midpoint`.
-/

namespace Hex.RealClosure.Bisection

variable {E : Type u} [Zero E] [DecidableEq E] [One E] [Add E] [Sub E] [Mul E]

/-- A cut either avoids the original roots or removes its exact linear factor.
Deflation retains the original leading scalar and the computed quotient. -/
inductive Mode (sign : E → Int) (p : DensePoly E) (point : E) where
  | regular (nonroot : sign (p.eval point) ≠ 0)
  | root (deflation : Deflation p point)

/-- The polynomial used after the cut: the original polynomial for a regular cut, and the
deflated quotient for a root cut. -/
@[expose] def Mode.head {sign : E → Int} {p : DensePoly E} {point : E} :
    Mode sign p point → DensePoly E
  | .regular _ => p
  | .root d => d.quotient

/-- The coefficient point emitted by a root cut, or no point for a regular cut. -/
@[expose] def Mode.removed {sign : E → Int} {p : DensePoly E} {point : E} :
    Mode sign p point → Option E
  | .regular _ => none
  | .root _ => some point

/-- A classified cut can emit only its own point. -/
theorem Mode.mem_removed {sign : E → Int} {p : DensePoly E} {point : E}
    (mode : Mode sign p point) (r : E) (h : r ∈ mode.removed) : r = point := by
  cases mode with
  | regular _ => simp [Mode.removed, Option.mem_def] at h
  | root _ => exact (Option.some.inj h).symm

/-- Test the cut using native signs and checked exact division. -/
@[expose] def Mode.read? (sign : E → Int) (p : DensePoly E) (point : E) : Option (Mode sign p point) :=
  if h : sign (p.eval point) = 0 then (deflate? p point).map Mode.root
  else some (.regular h)

variable [NatCast E] [Neg E] [Inv E]

/-- Two open domains with freshly checked endpoints, bound to one active polynomial.
A root cut uses the deflated polynomial on both sides. Regular prepared cuts
may retain the unchanged head's validated derivative chain. -/
structure Split (sign : E → Int) (p : DensePoly E) (lower upper : Endpoint E) (point : E) where
  private mk ::
  /-- A regular cut carries a proof that `sign (p.eval point) ≠ 0`. A root cut carries a
  deflation at `point`. -/
  mode : Mode sign p point
  /-- The prepared domain to the left of the cut. -/
  left : Sturm.PreparedDomain E
  /-- The prepared domain to the right of the cut. -/
  right : Sturm.PreparedDomain E
  /-- The left domain has the original sign, the head of `mode`, and runs from `lower` to the cut
  point. -/
  left_bound : left.sign = sign ∧ left.head = mode.head ∧
    left.lower = lower ∧ left.upper = .finite point
  /-- The right domain has the original sign, the head of `mode`, and runs from the cut point to
  `upper`. -/
  right_bound : right.sign = sign ∧ right.head = mode.head ∧
    right.lower = .finite point ∧ right.upper = upper

/-- Split only at a strictly interior coefficient point. Each side is prepared
against the actual active head, including a fresh derivative-gcd check. -/
def split? (sign : E → Int) (p : DensePoly E) (lower upper : Endpoint E) (point : E) :
    Option (Split sign p lower upper point) :=
  if lower.lt (EndpointSigns.ofSign sign) (.finite point) &&
      (Endpoint.finite point).lt (EndpointSigns.ofSign sign) upper then
    match Mode.read? sign p point with
    | none => none
    | some mode =>
      match hl : Sturm.prepare sign mode.head lower (.finite point) with
      | none => none
      | some left =>
        match hr : Sturm.prepare sign mode.head (.finite point) upper with
        | none => none
        | some right => some ⟨mode, left, right,
            Sturm.prepare_eq_some _ _ _ _ _ hl, Sturm.prepare_eq_some _ _ _ _ _ hr⟩
  else none

/-- Prepare a side of a cut from a validated chain for `p`. A regular cut
reuses the unchanged head's chain; deflation changes the head and therefore
prepares its derivative chain afresh. -/
def Mode.prepare? {sign : E → Int} {p : DensePoly E} (chain : Sturm.PreparedDomain E) {point : E}
    (mode : Mode sign p point) (lower upper : Endpoint E) :
    Option (Sturm.PreparedDomain E) :=
  match mode with
  | .regular _ => chain.withEndpoints? lower upper
  | .root d => Sturm.prepare sign d.quotient lower upper

/-- Cached preparation returns exactly the same whole domain as fresh work. -/
theorem Mode.prepare?_eq {sign : E → Int} {p : DensePoly E} (chain : Sturm.PreparedDomain E)
    (bound : chain.sign = sign ∧ chain.head = p) {point : E}
    (mode : Mode sign p point) (lower upper : Endpoint E) :
    mode.prepare? chain lower upper = Sturm.prepare sign mode.head lower upper := by
  cases mode with
  | regular nonroot =>
    rw [Mode.prepare?, chain.withEndpoints_eq, bound.1, bound.2]
    rfl
  | root d => rfl

/-- Split on a validated chain for `p`. The left side reuses the chain for a
regular cut and prepares the deflated head for a root cut; the right side
reuses the left side's chain in both cases, so a cut builds at most one chain. -/
def splitOn? {sign : E → Int} {p : DensePoly E} (chain : Sturm.PreparedDomain E)
    (bound : chain.sign = sign ∧ chain.head = p) (lower upper : Endpoint E) (point : E) :
    Option (Split sign p lower upper point) :=
  if lower.lt (EndpointSigns.ofSign sign) (.finite point) &&
      (Endpoint.finite point).lt (EndpointSigns.ofSign sign) upper then
    match Mode.read? sign p point with
    | none => none
    | some mode =>
      match hl : mode.prepare? chain lower (.finite point) with
      | none => none
      | some left =>
        have leftBound := Sturm.prepare_eq_some _ _ _ _ _
          ((mode.prepare?_eq chain bound _ _).symm.trans hl)
        match hr : left.withEndpoints? (.finite point) upper with
        | none => none
        | some right => some ⟨mode, left, right, leftBound,
            Sturm.prepare_eq_some _ _ _ _ _ (by
              have h := (left.withEndpoints_eq _ _).symm.trans hr
              rw [leftBound.2.1] at h
              rwa [leftBound.1] at h)⟩
  else none

/-- Splitting on a chain changes no output, including its mode and whole domains. -/
theorem splitOn?_eq {sign : E → Int} {p : DensePoly E} (chain : Sturm.PreparedDomain E)
    (bound : chain.sign = sign ∧ chain.head = p) (lower upper : Endpoint E) (point : E) :
    splitOn? chain bound lower upper point = split? sign p lower upper point := by
  unfold splitOn? split?
  split
  · cases hm : Mode.read? sign p point with
    | none => rfl
    | some mode =>
      have hl := mode.prepare?_eq chain bound lower (.finite point)
      have hr : ∀ left, Sturm.prepare sign mode.head lower (.finite point) = some left →
          left.withEndpoints? (.finite point) upper =
            Sturm.prepare sign mode.head (.finite point) upper := by
        intro left h
        have leftBound := Sturm.prepare_eq_some _ _ _ _ _ h
        rw [left.withEndpoints_eq, leftBound.1, leftBound.2.1]
      repeat' first | rfl | split
      all_goals grind
  · rfl

/-- Success means both actual preparations passed for the classified cut. -/
theorem split?_isSome (sign : E → Int) (p : DensePoly E) (lower upper : Endpoint E) (point : E) :
    (split? sign p lower upper point).isSome = true ↔
      lower.lt (EndpointSigns.ofSign sign) (.finite point) = true ∧
      (Endpoint.finite point).lt (EndpointSigns.ofSign sign) upper = true ∧
      ∃ mode, Mode.read? sign p point = some mode ∧
        (Sturm.prepare sign mode.head lower (.finite point)).isSome = true ∧
        (Sturm.prepare sign mode.head (.finite point) upper).isSome = true := by
  unfold split?
  split
  · rename_i hg
    rw [Bool.and_eq_true] at hg
    cases hc : Mode.read? sign p point with
    | none => simp
    | some mode =>
      cases hl : Sturm.prepare sign mode.head lower (.finite point) with
      | none =>
        simp [hl]
        split <;> simp_all
      | some left =>
        cases hr : Sturm.prepare sign mode.head (.finite point) upper with
        | none =>
          simp [hl, hr]
          split <;> simp_all
          all_goals split <;> simp_all
        | some right =>
          simp [hl, hr, hg.1, hg.2]
          split <;> simp_all
          all_goals split <;> simp_all
  · rename_i hg
    have hn : ¬ (lower.lt (EndpointSigns.ofSign sign) (.finite point) = true ∧
        (Endpoint.finite point).lt (EndpointSigns.ofSign sign) upper = true) := by
      simpa only [Bool.and_eq_true] using hg
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun h => hn ⟨h.1, h.2.1⟩

/-- The deterministic finite-interval midpoint uses ordinary native arithmetic. -/
@[expose] def midpoint (lower upper : E) : E := (lower + upper) * (1 + 1)⁻¹

/-- One finite bisection node, including checked removal of a midpoint root. -/
@[expose] def bisect? (sign : E → Int) (p : DensePoly E) (lower upper : E) :
    Option (Split sign p (.finite lower) (.finite upper) (midpoint lower upper)) :=
  split? sign p (.finite lower) (.finite upper) (midpoint lower upper)

end Hex.RealClosure.Bisection

/-- info: 'Hex.RealClosure.Bisection.split?_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Bisection.split?_isSome

/-- info: 'Hex.RealClosure.Bisection.splitOn?_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Bisection.splitOn?_eq
