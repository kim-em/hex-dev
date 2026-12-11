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

/-- Integer Horner evaluation of ascending coefficients at `x`. -/
@[expose]
noncomputable def hornerK (x : Int) : List Int → Int :=
  List.rec 0 fun c _ acc => Int.add c (Int.mul x acc)

/-- One homogenized Horner step on `(v, w)`. -/
@[expose]
noncomputable def homStep (n b c : Int) (acc : Int × Int) : Int × Int :=
  Prod.rec (motive := fun _ => Int × Int)
    (fun v w => (Int.add (Int.mul c w) (Int.mul n v), Int.mul w b)) acc

/-- Homogenized Horner evaluation at `n / b`. For ascending coefficients `cs`
of `f`, the result `(v, w)` has `w = b ^ cs.length` and `v * b = w * f(n/b)`. -/
@[expose]
noncomputable def homK (n b : Int) : List Int → Int × Int :=
  List.rec (0, 1) fun c _ acc => homStep n b c acc

/-- Kernel-reduced sign of ascending coefficients `cs` at a dyadic point. -/
@[expose]
noncomputable def signCoeffsK (cs : List Int) (x : Dyadic) : Int :=
  Dyadic.rec (signK (List.rec 0 (fun c _ _ => c) cs))
    (fun n k _ =>
      Int.rec
        (fun kn => Nat.rec (signK (hornerK n cs))
          (fun km _ => signK (homK n (Int.ofNat (Nat.pow 2 (Nat.succ km))) cs).1) kn)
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

/-- Compiled twin of `homK`. -/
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

/-- The kernel Horner fold equals its compiled twin. -/
theorem hornerK_eq (x : Int) : ∀ cs, hornerK x cs = horner x cs
  | [] => rfl
  | c :: cs => by
      show Int.add c (Int.mul x (hornerK x cs)) = c + x * horner x cs
      rw [hornerK_eq x cs]; rfl

/-- The kernel homogenized Horner fold equals its compiled twin. -/
theorem homK_eq (n b : Int) : ∀ cs, homK n b cs = hom n b cs
  | [] => rfl
  | c :: cs => by
      show homStep n b c (homK n b cs) = _
      rw [homK_eq n b cs]
      rfl

/-- The kernel coefficient sign equals its compiled twin. -/
theorem signCoeffsK_eq (cs : List Int) (x : Dyadic) :
    signCoeffsK cs x = signCoeffs cs x := by
  rcases x with _ | ⟨n, (_ | km) | km, _⟩
  · show signK (List.rec 0 (fun c _ _ => c) cs) = (cs.headD 0).sign
    cases cs <;> exact signK_eq _
  · show signK (hornerK n cs) = (horner n cs).sign
    rw [signK_eq, hornerK_eq]
  · show signK (homK n (Int.ofNat (Nat.pow 2 (Nat.succ km))) cs).1 = _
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
