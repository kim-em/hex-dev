/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealRoots.Var

public section

/-!
# Kernel-reduced dyadic signs and Sturm variations

The replay checkers evaluate integer polynomials at dyadic points only to read
a sign. `signAt p x` computes that sign with integer arithmetic alone: at
`x = n / 2^k` with `k > 0` it evaluates the homogenized form
`Σ cᵢ nⁱ 2^(k(d-i))` by Horner's rule, which has the sign of `p(x)`, and at
integral points it runs integer Horner. `varAt` counts zero-skipping sign
variations of a chain at `x` in the same pass.

The intermediate integers have about `deg · (|k| + log |n|)` bits. That
matches the numerator of `p(x)` when the odd part `n` has about `|k|` bits,
as for isolation endpoints, but exceeds the compact `Dyadic` value of
`evalDyadic` at points such as `2^-k` or `2^k` for large `k`. The replay only
evaluates at the endpoints of its certificates.

The kernel-facing definitions are `List.rec`, `Int.rec` and `Dyadic.rec`
folds over raw `Int` and `Nat` operations, so the kernel never unfolds
`Dyadic` normalization, instances or match compilation. Each has a
match-compiled twin used by compiled code through `@[csimp]`; the twins are
proved equal here. The equalities with `Hex.dyadicSign (p.evalDyadic x)` and
`Hex.sturmVarAt` are in `HexRCF.SignAt`.
-/

namespace Hex.RCF

namespace SignAt

/-- `1` on a negative integer, `0` otherwise. -/
@[expose]
noncomputable def negBit (v : Int) : Nat :=
  Int.rec (fun _ => 0) (fun _ => 1) v

/-- The sign of an integer as `-1`, `0` or `1`. -/
@[expose]
noncomputable def signK (v : Int) : Int :=
  Int.rec (fun m => Nat.rec 0 (fun _ _ => 1) m) (fun _ => Int.negSucc 0) v

/-- Continue with `v` after matching on its sign and on whether its magnitude
is zero. When the kernel can reduce `v` to a numeral, this does so, and a fold
that passes its accumulator through `force` builds no chain of pending
operations. -/
@[expose]
noncomputable def force {β : Sort _} (v : Int) (k : Int → β) : β :=
  Int.rec (motive := fun _ => β)
    (fun m => Nat.rec (motive := fun _ => β) (k (Int.ofNat 0))
      (fun m _ => k (Int.ofNat (Nat.succ m))) m)
    (fun m => Nat.rec (motive := fun _ => β) (k (Int.negSucc 0))
      (fun m _ => k (Int.negSucc (Nat.succ m))) m) v

/-- For `k ≥ 0`, whether `cs` has at most `k` entries. It reads at most `k + 1`
of them, forcing the counter at each step. -/
@[expose]
noncomputable def lengthAtMost (cs : List Int) (k : Int) : Bool :=
  List.rec (motive := fun _ => Int → Bool) (fun _ => true)
    (fun _ _ rest k => force (Int.sub k 1) fun k =>
      Int.rec (motive := fun _ => Bool) (fun _ => rest k) (fun _ => false) k) cs k

/-- Horner evaluation from the leading coefficient with a forced accumulator.
The fold adds no kernel recursion depth per coefficient; reducing each
coefficient and `x` is separate. -/
@[expose]
noncomputable def hornerLoop (x : Int) (cs : List Int) : Int :=
  List.rec (motive := fun _ => Int → Int) (fun acc => acc)
    (fun c _ rest acc => force (Int.add c (Int.mul x acc)) rest) cs.reverse 0

/-- Integer Horner evaluation of ascending coefficients at `x`. Up to 256
coefficients it is the right fold, which the kernel replay measured as no
slower than {name}`hornerLoop` on short lists; longer lists use
{name}`hornerLoop`. -/
@[expose]
noncomputable def hornerK (x : Int) (cs : List Int) : Int :=
  Bool.rec (hornerLoop x cs) (List.rec 0 (fun c _ acc => Int.add c (Int.mul x acc)) cs)
    (lengthAtMost cs 256)

/-- One homogenized Horner step on `(v, w)`. -/
@[expose]
noncomputable def homStep (n b c : Int) (acc : Int × Int) : Int × Int :=
  Prod.rec (motive := fun _ => Int × Int)
    (fun v w => (Int.add (Int.mul c w) (Int.mul n v), Int.mul w b)) acc

/-- Homogenized Horner evaluation from the leading coefficient with forced
accumulators. The scale is multiplied by `b` only when a coefficient remains.
Like {name}`hornerLoop`, the fold adds no kernel recursion depth per
coefficient. -/
@[expose]
noncomputable def homLoop (n b : Int) (cs : List Int) : Int :=
  List.rec (motive := fun _ => Int → Int → Int) (fun v _ => v)
    (fun c t rest v w =>
      force (Int.add (Int.mul c w) (Int.mul n v)) fun v' =>
        List.rec (motive := fun _ => Int) (rest v' w)
          (fun _ _ _ => force (Int.mul w b) (rest v')) t)
    cs.reverse 0 1

/-- Homogenized Horner evaluation at `n / b` with `b ≠ 0`: for ascending
coefficients `cs` of `f`, the numerator `v` with
`v * b = b ^ cs.length * f(n/b)`. Up to 256 coefficients it is the right fold
of {name}`homStep`; longer lists use {name}`homLoop`. -/
@[expose]
noncomputable def homK (n b : Int) (cs : List Int) : Int :=
  Bool.rec (homLoop n b cs)
    (List.rec (motive := fun _ => Int × Int) (0, 1) (fun c _ acc => homStep n b c acc) cs).1
    (lengthAtMost cs 256)

/-- Kernel-reduced sign of ascending coefficients `cs` at a dyadic point. -/
@[expose]
noncomputable def signCoeffsK (cs : List Int) (x : Dyadic) : Int :=
  Dyadic.rec (signK (List.rec 0 (fun c _ _ => c) cs))
    (fun n k _ =>
      Int.rec
        (fun kn => Nat.rec (signK (hornerK n cs))
          (fun km _ => signK (homK n (Int.ofNat (Nat.pow 2 (Nat.succ km))) cs)) kn)
        (fun km => signK (hornerK (Int.mul n (Int.ofNat (Nat.pow 2 (Nat.succ km)))) cs)) k)
    x

/-- One zero-skipping variation step: a zero sign keeps the previous nonzero
sign, and a nonzero sign adds one exactly when it is opposite to it. -/
@[expose]
noncomputable def stepK (s last : Int) (rest : Int → Nat) : Nat :=
  Int.rec
    (fun m => Nat.rec (rest last) (fun _ _ => Nat.add (negBit (Int.mul last s)) (rest s)) m)
    (fun _ => Nat.add (negBit (Int.mul last s)) (rest s)) s

/-- Kernel-reduced zero-skipping variations of a chain at `x`, given the last
nonzero sign seen (`0` before the first). -/
@[expose]
noncomputable def varChainK (x : Dyadic) : List ZPoly → Int → Nat :=
  List.rec (fun _ => 0) fun q _ rest last =>
    stepK (signCoeffsK (DensePoly.coeffs q).toList x) last rest

/-! ## Compiled twins -/

/-- Compiled twin of `hornerK`. -/
@[expose]
def horner (x : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + x * horner x cs

/-- Compiled twin of `homK`, returning the numerator with the scale
`b ^ cs.length`. -/
@[expose]
def hom (n b : Int) : List Int → Int × Int
  | [] => (0, 1)
  | c :: cs =>
      let acc := hom n b cs
      (c * acc.2 + n * acc.1, acc.2 * b)

/-- Compiled twin of `signCoeffsK`. -/
@[expose]
def signCoeffs (cs : List Int) : Dyadic → Int
  | .zero => (cs.headD 0).sign
  | .ofOdd n (.ofNat 0) _ => (horner n cs).sign
  | .ofOdd n (.ofNat (km + 1)) _ => (hom n (2 ^ (km + 1) : Nat) cs).1.sign
  | .ofOdd n (.negSucc km) _ => (horner (n * (2 ^ (km + 1) : Nat)) cs).sign

/-- Compiled twin of `stepK`. -/
@[expose]
def step (s last : Int) (rest : Int → Nat) : Nat :=
  if s = 0 then rest last
  else (if last * s < 0 then 1 else 0) + rest s

/-- Compiled twin of `varChainK`. -/
@[expose]
def varChain (x : Dyadic) : List ZPoly → Int → Nat
  | [], _ => 0
  | q :: qs, last => step (signCoeffs (DensePoly.coeffs q).toList x) last (varChain x qs)

/-- The kernel sign is `Int.sign`. -/
theorem signK_eq (v : Int) : signK v = v.sign := by
  rcases v with (_ | _) | _ <;> rfl

/-- `negBit` tests negativity. -/
theorem negBit_eq (v : Int) : negBit v = if v < 0 then 1 else 0 := by
  rcases v with m | m
  · show 0 = _
    simp only [Int.ofNat_eq_natCast]
    split <;> omega
  · show 1 = _
    split <;> omega

/-- `force` only sequences evaluation. -/
theorem force_eq {β : Sort _} (v : Int) (k : Int → β) : force v k = k v := by
  rcases v with (_ | m) | (_ | m) <;> rfl

private theorem hornerLoop_fold (x : Int) : ∀ (r : List Int) (acc : Int),
    List.rec (motive := fun _ => Int → Int) (fun acc => acc)
        (fun c _ rest acc => force (Int.add c (Int.mul x acc)) rest) r acc =
      r.foldl (fun a c => c + x * a) acc
  | [], _ => rfl
  | c :: r, acc => by
      show force (Int.add c (Int.mul x acc)) _ = _
      rw [force_eq, hornerLoop_fold x r]
      rfl

private theorem horner_foldl (x : Int) : ∀ cs : List Int,
    horner x cs = cs.reverse.foldl (fun a c => c + x * a) 0
  | [] => rfl
  | c :: cs => by
      rw [List.reverse_cons, List.foldl_append, ← horner_foldl x cs]
      rfl

private theorem hornerFold_eq (x : Int) : ∀ cs : List Int,
    List.rec 0 (fun c _ acc => Int.add c (Int.mul x acc)) cs = horner x cs
  | [] => rfl
  | c :: cs => by
      show Int.add c (Int.mul x (List.rec 0 _ cs)) = c + x * horner x cs
      rw [hornerFold_eq x cs]; rfl

/-- The kernel Horner evaluation equals its compiled twin. -/
theorem hornerK_eq (x : Int) (cs : List Int) : hornerK x cs = horner x cs := by
  unfold hornerK
  cases lengthAtMost cs 256
  · show hornerLoop x cs = _
    rw [hornerLoop, hornerLoop_fold, horner_foldl]
  · exact hornerFold_eq x cs

private theorem homLoop_fold (n b : Int) : ∀ (r : List Int) (v w : Int),
    List.rec (motive := fun _ => Int → Int → Int) (fun v _ => v)
        (fun c t rest v w =>
          force (Int.add (Int.mul c w) (Int.mul n v)) fun v' =>
            List.rec (motive := fun _ => Int) (rest v' w)
              (fun _ _ _ => force (Int.mul w b) (rest v')) t)
        r v w =
      (r.foldl (fun a c => (c * a.2 + n * a.1, a.2 * b)) (v, w)).1
  | [], _, _ => rfl
  | [c], v, w => by
      show force (Int.add (Int.mul c w) (Int.mul n v)) _ = _
      rw [force_eq]
      rfl
  | c :: c' :: r, v, w => by
      show force (Int.add (Int.mul c w) (Int.mul n v)) _ = _
      rw [force_eq]
      show force (Int.mul w b) _ = _
      rw [force_eq, homLoop_fold n b (c' :: r)]
      rfl

private theorem hom_foldl (n b : Int) : ∀ cs : List Int,
    hom n b cs = cs.reverse.foldl (fun a c => (c * a.2 + n * a.1, a.2 * b)) (0, 1)
  | [] => rfl
  | c :: cs => by
      rw [List.reverse_cons, List.foldl_append, ← hom_foldl n b cs]
      rfl

private theorem homFold_eq (n b : Int) : ∀ cs : List Int,
    List.rec (motive := fun _ => Int × Int) (0, 1) (fun c _ acc => homStep n b c acc) cs =
      hom n b cs
  | [] => rfl
  | c :: cs => by
      show homStep n b c (List.rec (motive := fun _ => Int × Int) (0, 1) _ cs) = _
      rw [homFold_eq n b cs]
      rfl

/-- The kernel homogenized Horner evaluation is the numerator of its compiled
twin. -/
theorem homK_eq (n b : Int) (cs : List Int) : homK n b cs = (hom n b cs).1 := by
  unfold homK
  cases lengthAtMost cs 256
  · show homLoop n b cs = _
    rw [homLoop, homLoop_fold, hom_foldl]
  · show (List.rec (motive := fun _ => Int × Int) (0, 1) _ cs).1 = _
    rw [homFold_eq]

/-- The kernel coefficient sign equals its compiled twin. -/
theorem signCoeffsK_eq (cs : List Int) (x : Dyadic) :
    signCoeffsK cs x = signCoeffs cs x := by
  rcases x with _ | ⟨n, (_ | km) | km, _⟩
  · show signK (List.rec 0 (fun c _ _ => c) cs) = (cs.headD 0).sign
    cases cs <;> exact signK_eq _
  · show signK (hornerK n cs) = (horner n cs).sign
    rw [signK_eq, hornerK_eq]
  · show signK (homK n (Int.ofNat (Nat.pow 2 (Nat.succ km))) cs) = _
    rw [signK_eq, homK_eq]
    rfl
  · show signK (hornerK (Int.mul n (Int.ofNat (Nat.pow 2 (Nat.succ km)))) cs) = _
    rw [signK_eq, hornerK_eq]
    rfl

/-- The kernel variation step equals its compiled twin. -/
theorem stepK_eq (s last : Int) (rest : Int → Nat) :
    stepK s last rest = step s last rest := by
  rcases s with (_ | m) | m
  · show rest last = _
    simp [step]
  · show Nat.add (negBit (Int.mul last (Int.ofNat (m + 1)))) (rest (Int.ofNat (m + 1))) = _
    have h : Int.ofNat (m + 1) ≠ 0 := by simp only [Int.ofNat_eq_natCast]; omega
    simp only [step, h, ↓reduceIte, negBit_eq]
    rfl
  · show Nat.add (negBit (Int.mul last (Int.negSucc m))) (rest (Int.negSucc m)) = _
    simp only [step, Int.negSucc_ne_zero, ↓reduceIte, negBit_eq]
    rfl

/-- The kernel variation fold equals its compiled twin. -/
theorem varChainK_eq (x : Dyadic) : ∀ qs last, varChainK x qs last = varChain x qs last
  | [], _ => rfl
  | q :: qs, last => by
      show stepK (signCoeffsK (DensePoly.coeffs q).toList x) last (varChainK x qs) = _
      rw [stepK_eq, signCoeffsK_eq]
      have : varChainK x qs = varChain x qs := funext (varChainK_eq x qs)
      rw [this]
      rfl

end SignAt

/-- Exact sign of an integer polynomial at a dyadic point, computed by
integer arithmetic on the homogenized polynomial. Equal to
`Hex.dyadicSign (p.evalDyadic x)` (`HexRCF.SignAt`). -/
@[expose]
noncomputable def signAt (p : ZPoly) (x : Dyadic) : Int :=
  SignAt.signCoeffsK (DensePoly.coeffs p).toList x

/-- Compiled implementation of `signAt`. -/
@[expose]
def signAtImpl (p : ZPoly) (x : Dyadic) : Int :=
  SignAt.signCoeffs (DensePoly.coeffs p).toList x

/-- Compiled code evaluates `signAt` through `signAtImpl`. -/
@[csimp] theorem signAt_eq_impl : @signAt = @signAtImpl := by
  funext p x
  exact SignAt.signCoeffsK_eq _ _

/-- Zero-skipping sign variations of a chain at a dyadic point. Equal to
`Hex.sturmVarAt` (`HexRCF.SignAt`). -/
@[expose]
noncomputable def varAt (chain : Array ZPoly) (x : Dyadic) : Nat :=
  SignAt.varChainK x chain.toList 0

/-- Compiled implementation of `varAt`. -/
@[expose]
def varAtImpl (chain : Array ZPoly) (x : Dyadic) : Nat :=
  SignAt.varChain x chain.toList 0

/-- Compiled code evaluates `varAt` through `varAtImpl`. -/
@[csimp] theorem varAt_eq_impl : @varAt = @varAtImpl := by
  funext chain x
  exact SignAt.varChainK_eq _ _ _

end Hex.RCF
