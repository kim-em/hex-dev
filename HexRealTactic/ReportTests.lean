/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic

/-!
# Tests of the report of `rcf` when no method proves the goal

One goal for each kind of report: a false goal, an attempt that runs out of heartbeats, a fixed
limit, a goal that is not a comparison of reals, a purified goal, a decisive false verdict, a
replay that the kernel stops, and a replay that overruns the elaborator's heartbeat counter.
Each suggestion that a report makes is followed by a test that it works. -/

namespace Hex.RealTactic.ReportTests

set_option rcf.times false

/-! ## A false goal under hypotheses

`nra` finds a counterexample that satisfies every hypothesis it reads, and the report names it.
With hypotheses in the context, dispatch does not stop at one method's false verdict; the report
says that the goal is false once the counterexample checks on the goal as stated. -/

/--
error: rcf: the goal is false.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  the closed computation is false
  nra            the goal is false; the search found a counterexample: p = -2, t1 = -1, t2 = -3/4
  cad            the goal is false for some value of the parameters
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 0
Counterexample (checked by norm_num): p = -2, t1 = -1, t2 = -3/4 (satisfies hp, h)
-/
#guard_msgs in
example (p t1 t2 : ℝ) (hp : p < -1) (h : t1 < t2) : (-p) * t1 < (1 - p) * t2 := by rcf

/-! ## Heartbeats

Which stage each method was in when it stopped depends on where it last polled, so the tests
check the header and the advice. -/

/-- error: rcf: no method proved the goal; 1 attempt ran out of heartbeats. -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 200 in
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by rcf

/--
Try: the methods share the declaration's maxHeartbeats, the cheaper ones first. To give them more, write `set_option maxHeartbeats 2000 in` before the declaration; `rcf (method := .psatz)` then runs the method that stopped last alone.
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 200 in
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by rcf

-- At the suggested budget, `rcf` proves the goal.
set_option maxHeartbeats 2000 in
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by rcf

-- A pinned method runs with what is left of the call's limit after the reserve, as each attempt
-- of dispatch does, so when it runs out of heartbeats the reserve is still left for the
-- elaborator's steps after the call (#12262). Its timeout names the declaration's limit, not the
-- lower one the method ran under, and still names the stage where the method stopped.
open Lean Meta Elab Tactic in
set_option maxHeartbeats 4000 in
example (b c : ℝ) (_hb₀ : 0 < b ^ 2) (_hb : b ^ 2 ≤ 1) (_hc : 16 * c ^ 2 ≤ 1) : True := by
  run_tac do
    let ctx ← readThe Core.Context
    let main ← getMainGoal
    let goal ← withMainContext do
      let (b, c) := (mkIdent `b, mkIdent `c)
      mkFreshExprMVar (← elabTerm (← `(∀ x y : ℝ,
        4 * $b ^ 2 * (x - $c) ^ 2 + 16 * y ^ 2 ≤ $b ^ 2 → x ^ 2 + y ^ 2 ≤ 1)) none)
    setGoals [goal.mvarId!]
    let msg ← tryCatchRuntimeEx
        (do evalTactic (← `(tactic| rcf (method := .nra))); pure "proved")
      fun e => do
        unless e.isMaxHeartbeat do throw e
        (← addMessageContext e.toMessageData).toString
    let used := (← IO.getNumHeartbeats) - ctx.initHeartbeats
    unless used < ctx.maxHeartbeats &&
        msg.startsWith "(deterministic) timeout at `" &&
        (msg.splitOn "`, maximum number of heartbeats (4000) has been reached").length == 2 do
      throwError "pinned nra under maxHeartbeats 4000: used {used}: {msg}"
    main.assign (mkConst ``True.intro)
    setGoals []

/-! A conjunct of a split goal starts only when `startable?`, splitDispatch's only check before a
conjunct, gives it a budget: not once the limit is spent, even with more than the kernel's unit
of `1000` left, and not with less than that unit left when the spent point is lower. A goal
whose earlier conjuncts leave the counter between these points needs heartbeat counts tuned to
the toolchain, so the check is tested on the counter directly. -/

open Lean in
/-- `startable?` with `used` heartbeats used of a limit of `limit`, in Core's units. The counter
is advanced by `used` for the check and put back after it. -/
private meta def startableAt (limit used : Nat) : CoreM (Option Nat) := do
  let now ← IO.getNumHeartbeats
  IO.setNumHeartbeats (now + used)
  try
    withTheReader Core.Context (fun c => { c with maxHeartbeats := limit, initHeartbeats := now })
      startable?
  finally
    IO.setNumHeartbeats now

#guard_msgs in
run_meta do
  -- Under a limit of 50000000 the reserve is 1000000 and the limit is spent below 50000 left.
  let limit := 50000000
  -- 20000 left: more than `1000`, but spent.
  if let some n ← startableAt limit (limit - 1000000 - 20000) then
    throwError "started with {n} of 20000 left"
  -- 80000 left: not spent, and the conjunct starts with what is left.
  let some n ← startableAt limit (limit - 1000000 - 80000) | throwError "refused with 80000 left"
  unless 79000 ≤ n && n ≤ 80000 do throwError "started with {n} of 80000 left"
  -- Under a limit of 500000 the reserve is 10000 and the spent point is 500 left: 800 left is not
  -- spent, but is less than `1000`.
  if let some n ← startableAt 500000 (500000 - 10000 - 800) then
    throwError "started with {n} of 800 left"

/-! ## A fixed limit -/

/--
error: rcf: no method proved the goal.
  univariate  reflected coefficient bits (fixed limit) exceeded: limit 16384
  not allowed by `methods`: psatz, virtual_subst, nra, cad
No option raises a fixed limit; only a smaller statement of the goal can fit under it.
-/
#guard_msgs in
example : ∀ x : ℝ, 0 ≤ (1.5 * x) ^ 4000 := by rcf (methods := [.rcf])

/-! ## A comparison that is not real -/

/--
error: rcf: the goal has a comparison whose sides are not real numbers, which no method reads:
  0 = 1
If the hypotheses are contradictory, try `exfalso` and then `rcf`.
-/
#guard_msgs in
example (x : ℝ) (h : x ^ 2 < 0) : (0 : ℕ) = 1 := by rcf

example (x : ℝ) (h : x ^ 2 < 0) : (0 : ℕ) = 1 := by
  exfalso
  rcf

/-! ## Purification -/

/--
error: rcf: no method proved the goal.
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 0
  psatz          not applicable: the goal is not polynomial: it contains Real.exp x
  virtual_subst  not applicable: the goal is not polynomial: it contains Real.exp x
  nra            not applicable: the goal is not polynomial: it contains Real.exp x
  cad            not applicable: the goal is not polynomial: it contains Real.exp x
After purification (ρ₁ := Real.exp x (opaque terms generalized)):
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  the formula it read from the purified goal is false, which does not decide the goal
  nra            the formula it read from the purified goal is false, which does not decide the goal
  cad            the formula it read from the purified goal is false, which does not decide the goal
No counterexample to the goal was verified: a candidate counterexample, x = 1, did not check: neither norm_num nor the univariate method proved ¬Real.exp 1 ≥ 1.
Try: state what the proof needs about the purified terms as hypotheses, with `have`, and run `rcf` again without hints: the methods then use them, purified with the goal.
-/
#guard_msgs in
example (x : ℝ) (hx : 0 ≤ x) : Real.exp x ≥ 1 := by rcf

example (x : ℝ) (hx : 0 ≤ x) (h : x + 1 ≤ Real.exp x) : Real.exp x ≥ 1 := by rcf

-- A closed scalar whose value exceeds `Purify.maxBits` is read as an opaque term, and the note
-- names the guard and its variable.
/--
error: rcf: no method proved the goal.
  virtual_subst  not applicable: the goal is not polynomial: it contains Real.exp x
  not allowed by `methods`: univariate, psatz, nra, cad
After purification (ρ₁ := Real.exp x, ρ₂ := 1e-5000 (opaque terms generalized; ρ₂ is a closed scalar whose evaluation exceeded maxBits = 4096 bits)):
  virtual_subst  the formula it read from the purified goal is false, which does not decide the goal
No counterexample to the goal was verified: a candidate counterexample, x = 1, did not check: neither norm_num nor the univariate method proved 1 = 1e-5000.
Try: state what the proof needs about the purified terms as hypotheses, with `have`, and run `rcf` again without hints: the methods then use them, purified with the goal.
-/
#guard_msgs in
example (x : ℝ) (h : x = 1e-5000) : Real.exp x > x := by rcf (methods := [.virtualSubst])

-- The same through an operand: the cast has no value because the rational it casts exceeds
-- `Purify.maxBits`.
/--
error: rcf: no method proved the goal.
  virtual_subst  not applicable: the goal is not polynomial: it contains Real.exp x
  not allowed by `methods`: univariate, psatz, nra, cad
After purification (ρ₁ := Real.exp x, ρ₂ := ↑1e-5000 (opaque terms generalized; ρ₂ is a closed scalar whose evaluation exceeded maxBits = 4096 bits)):
  virtual_subst  the formula it read from the purified goal is false, which does not decide the goal
No counterexample to the goal was verified: a candidate counterexample, x = 1, did not check: neither norm_num nor the univariate method proved 1 = ↑1e-5000.
Try: state what the proof needs about the purified terms as hypotheses, with `have`, and run `rcf` again without hints: the methods then use them, purified with the goal.
-/
#guard_msgs in
example (x : ℝ) (h : x = ((1e-5000 : ℚ) : ℝ)) : Real.exp x > x := by
  rcf (methods := [.virtualSubst])

/-! ## A shortened reason -/

/--
error: rcf: no method proved the goal.
  virtual_subst  `y` has degree 8, above the quadratic bound 2
  nra            model export failed: sample field degree (fixed limit) exportDegree = 64 exceeded: no sample coordinate's field contains the others, and their degrees have product 72
  cad            certificate export failed: sample field degree (fixed limit) exportDegree = 64 exceeded: no sample coordinate's field contains the others, and their degrees have product 72 (under Collins' operator, the fallback from Lazard's)
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 2
  psatz          not applicable: it needs one block of `∀` quantifiers
`rcf (method := .virtualSubst)` reports the full reason.
-/
#guard_msgs in
example : ∃ x y : ℝ, x ^ 9 = 2 ∧ y ^ 8 = 3 := by rcf

/-! ## A decisive false verdict -/

/--
error: rcf: the goal is false, so no further method was tried.
  virtual_subst  the closed computation is false
Its negation is proved (checked by rcf).
-/
#guard_msgs in
example : ∃ x y : ℝ, x * x + y * y < 0 := by rcf

/-! ## A false verdict is reported only when it is verified

`rcf` says that a goal is false only when the negation of its closure is kernel-checked. Here the
methods' false verdicts on the purified goal come from compiled computations, and the
counterexample of `nra`'s search is checked by `norm_num` on the statement as written, where
`-1 / 0 = 0`. -/

/--
error: rcf: the goal is false.
  psatz          division by a non-constant expression is unsupported
                   x / y
  virtual_subst  division by a non-constant expression is unsupported
                   x / y
  nra            division by a non-constant expression is unsupported
                   x / y
  cad            division by a non-constant expression is unsupported
                   x / y
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 0
After purification (ρ₁ := x / y):
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  branch y = 0 (1 of 2 branches proved before it): the formula it read from the purified goal is false, which does not decide the goal
  nra            branch y = 0 (1 of 2 branches proved before it): the formula it read from the purified goal is false, which does not decide the goal
  cad            branch y = 0 (1 of 2 branches proved before it): the formula it read from the purified goal is false, which does not decide the goal
Counterexample (checked by norm_num): x = -1, y = 0
-/
#guard_msgs in
example (x y : ℝ) : (x / y) * y = x := by rcf

/-- Check the goal `p x` over a real local `x`, for `p` elaborated from `stx`, at `x = q`
(`Refute.verify`), proving no residue, and log the outcome. -/
private meta def checkAt (stx : Lean.Term) (q : Rat) : Lean.Elab.Tactic.TacticM Unit := do
  let p ← Lean.Elab.Term.elabTermAndSynthesize stx none
  Lean.Meta.withLocalDeclD `x (Lean.mkConst ``Real) fun x => do
    let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (p.beta #[x])
    let values : Std.HashMap Lean.FVarId Rat := ({} : Std.HashMap _ _).insert x.fvarId! q
    let o ← Refute.verify g.mvarId! (fun _ => pure (.ok values)) fun _ _ => pure false
    Lean.logInfo m!"{if o.isVerified then "verified" else "not verified"}: {o.text}"

/-! A candidate that refutes a weakened goal need not refute the goal. With the defining
constraint of `ρ := x / x` dropped, `ρ ≤ 1` fails at `x = 0`, `ρ = 2`; but `0 / 0 = 0`, so
`x / x ≤ 1` holds there, and the check fails. So with `ρ := √x` in `ρ ^ 2 ≤ |x|` at `x = -1`,
since `√(-1) = 0`. A value that does refute the goal checks. -/

/--
info: not verified: a candidate counterexample, x = 0, did not check: neither norm_num nor the univariate method proved ¬0 / 0 ≤ 1
-/
#guard_msgs in
set_option linter.unusedTactic false in
example : True := by
  run_tac do checkAt (← `(fun x : ℝ => x / x ≤ 1)) 0
  trivial

/--
info: not verified: a candidate counterexample, x = -1, did not check: neither norm_num nor the univariate method proved ¬√(-1) ^ 2 ≤ |(-1)|
-/
#guard_msgs in
set_option linter.unusedTactic false in
example : True := by
  run_tac do checkAt (← `(fun x : ℝ => Real.sqrt x ^ 2 ≤ |x|)) (-1)
  trivial

/--
info: verified: Counterexample (checked by norm_num): x = -1
-/
#guard_msgs in
set_option linter.unusedTactic false in
example : True := by
  run_tac do checkAt (← `(fun x : ℝ => Real.sqrt (x ^ 2) = x)) (-1)
  trivial

/-! Inside the proof of a residue no counterexample is checked, so that the check never runs
inside itself; the trace says so. -/

/--
info: not verified: no counterexample is checked inside the proof of a residue
---
trace: [rcf.dispatch] refute: not run inside the proof of a residue
-/
#guard_msgs in
set_option trace.rcf.dispatch true in
set_option linter.unusedTactic false in
example : True := by
  run_tac do Refute.asResidue (checkAt (← `(fun x : ℝ => Real.sqrt (x ^ 2) = x)) (-1))
  trivial

/-- Check the conjunct `leaf` of the goal `goal`, both elaborated from syntax over a real local
`a`, with `Refute.check`, proving no residue, and lift its refutation to the goal
(`Refute.lift`); log whether each step succeeded. -/
private meta def liftAt (goal leaf : Lean.Term) : Lean.Elab.Tactic.TacticM Unit := do
  let p ← Lean.Elab.Term.elabTermAndSynthesize goal none
  let l ← Lean.Elab.Term.elabTermAndSynthesize leaf none
  Lean.Meta.withLocalDeclD `a (Lean.mkConst ``Real) fun a => do
    let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (p.beta #[a])
    let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (l.beta #[a])
    let .verified _ np ← Refute.check m.mvarId! fun _ _ => pure false
      | Lean.logInfo "the conjunct is not refuted"
    match ← Refute.lift g.mvarId! (l.beta #[a]) np with
    | some proof => Lean.logInfo m!"lifted: {← Lean.Meta.inferType proof}"
    | none => Lean.logInfo "not lifted"

/-! A conjunct's refutation proves the goal's negation through the projection of the goal onto
the conjunct, under the binders, here the second conjunct of a nested block. A statement that is
not a conjunct of the goal is not lifted. -/

/--
info: lifted: (∀ (a x : ℝ), x ≥ a → 0 ≤ x * x ∧ ∀ (y : ℝ), x + y ^ 2 ≥ a ∧ y < a) → False
-/
#guard_msgs in
set_option linter.unusedTactic false in
example : True := by
  run_tac do
    let goal ← `(fun a : ℝ => ∀ x : ℝ, x ≥ a → (0 ≤ x * x ∧ ∀ y : ℝ, x + y ^ 2 ≥ a ∧ y < a))
    liftAt goal (← `(fun a : ℝ => ∀ x : ℝ, x ≥ a → ∀ y : ℝ, y < a))
  trivial

/-- info: not lifted -/
#guard_msgs in
set_option linter.unusedTactic false in
example : True := by
  run_tac do
    liftAt (← `(fun a : ℝ => ∀ x : ℝ, 0 ≤ x * x ∧ x < a)) (← `(fun a : ℝ => ∀ x : ℝ, x < a + 1))
  trivial

/-! A local definition keeps its stored value, also one made by `have`, which the goal cannot
unfold: a refutation at that value refutes the goal for every value. The evidence names a local
definition that the instance depends on, and not one it does not. -/

/--
error: cad: the goal is false
Its negation is proved (checked by rcf).
-/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by
  have n : Nat := 0
  rcf (method := .cad)

/--
error: rcf: the goal is false, so no further method was tried.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  the closed computation is false
Counterexample (checked by norm_num): x = 0, with r := 2
-/
#guard_msgs in
example : True := by
  have r : ℝ := 2
  have : ∀ x : ℝ, x + r > 3 := by rcf
  trivial

/-! A definition is named when one that the instance depends on uses it, and not when only an
unused one does. -/

/--
error: rcf: the goal is false, so no further method was tried.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  the closed computation is false
Counterexample (checked by norm_num): x = 0, with r := 2, s := r + 1
-/
#guard_msgs in
example : True := by
  have r : ℝ := 2
  have s : ℝ := r + 1
  have : ∀ x : ℝ, x + s > 4 := by rcf
  trivial

/--
error: rcf: the goal is false, so no further method was tried.
  univariate  the universal sentence is false on the open cell at dyadic sample -9
Counterexample (checked by norm_num): x = 0
-/
#guard_msgs in
example : True := by
  have r : ℝ := 2
  have s : ℝ := r + 1
  have : ∀ x : ℝ, x > 4 := by rcf
  trivial

/-! A goal false without a counterexample, an existential one, is verified by proving its
negation, the residue, by `rcf`; the trace names the residue. -/

open Lean Elab Command in
/-- The messages of `cmd`, which is elaborated and then rolled back. -/
private meta def messagesOf (cmd : TSyntax `command) : CommandElabM (List String) := do
  let saved ← get
  elabCommand cmd
  let texts ← (← get).messages.toList.mapM (·.toString)
  set saved
  return texts

open Lean Elab Command in
run_cmd do
  let texts ← messagesOf (← `(command| set_option trace.rcf.dispatch true in
    example : ∃ x : ℝ, x * x < 0 := by rcf))
  unless texts.any (·.contains "refute: the residue ¬∃ x, x * x < 0 is tried by rcf, which") do
    throwError "the proof of the residue is not traced: {texts}"
  unless texts.any (·.contains "Its negation is proved (checked by rcf).") do
    throwError "the goal is not reported false: {texts}"

/-! ## A comparison that is not real, under an antecedent that purification introduces

The univariate method stops at the comparison of naturals, but the goal does not need it: after
purification a polynomial method proves the goal from `0 < ρ₁`. -/

example : ∀ x : ℝ, (0 : ℕ) = 1 → Real.exp x > 0 := by rcf

/-! ## A replay that the kernel stops

A tactic-level `set_option maxHeartbeats` sets the kernel's limit for the replays and leaves the
elaborator's budget for the goal unchanged. `cad` replays its certificate in a task of its own and
waits for the kernel's verdict, so a replay that the kernel stops is an error of the attempt: the
error of `cad` alone, and a row of the report when `rcf` tries every method. -/

/-- error: (kernel) deterministic timeout -/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by
  set_option maxHeartbeats 1 in rcf (method := .cad)

/--
error: rcf: no method proved the goal; 3 attempts ran out of heartbeats.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  kernel check timed out at maxHeartbeats 1
  nra            kernel check timed out at maxHeartbeats 1
  cad            kernel check timed out at maxHeartbeats 1
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 2
Try: the methods share the declaration's maxHeartbeats, the cheaper ones first. To give them more, write `set_option maxHeartbeats 2000000 in` before the declaration; `rcf (method := .cad)` then runs the method that stopped last alone.
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by
  set_option maxHeartbeats 1 in rcf

-- The suggested budget, for the suggested method.
set_option maxHeartbeats 2000000 in
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by rcf (method := .cad)

/-! ## A replay that overruns the elaborator's counter

`virtual_subst` replays its certificates in the elaborator's thread. The kernel stops a replay by
its own count of steps, but the replay's allocations count on the thread's heartbeat counter, at
several per step, so a replay can take the declaration past its limit. `rcf` lowers the counter
back to where the limit less the reserve is used up (`settle`). The report is shown, rather than
Lean's bare heartbeat timeout when the caller admits the goal after logging it. -/

/--
error: rcf: no method proved the goal; 1 attempt ran out of heartbeats.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  kernel check timed out at maxHeartbeats 1000
  univariate     not applicable: the goal mentions 1 real variable(s) of the local context
  nra            not tried: this call's maxHeartbeats was spent before it
  cad            not tried: this call's maxHeartbeats was spent before it
  purification  not tried: this call's maxHeartbeats was spent before it
Try: the methods share the declaration's maxHeartbeats, the cheaper ones first. To give them more, write `set_option maxHeartbeats 10000 in` before the declaration; `rcf (method := .virtualSubst)` then runs the method that stopped last alone.
-/
#guard_msgs in
set_option maxHeartbeats 1000 in
example (a : ℝ) (_ha : a > 0) : ∀ x : ℝ, x ^ 1536 + a > 0 := by rcf

-- The advice's tenfold budget is a heuristic, and a known limit here: at the suggested 10000
-- the method stops, and `maxHeartbeats 30000` proves the goal.
/-- error: (deterministic) timeout at `isDefEq`, maximum number of heartbeats (10000) has been reached -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 10000 in
example (a : ℝ) (_ha : a > 0) : ∀ x : ℝ, x ^ 1536 + a > 0 := by rcf (method := .virtualSubst)
set_option maxHeartbeats 30000 in
example (a : ℝ) (_ha : a > 0) : ∀ x : ℝ, x ^ 1536 + a > 0 := by rcf (method := .virtualSubst)

-- `trace.rcf.limits` shows the step that lowers the counter, by a number of heartbeats that is
-- not pinned here. The test drops the error, which is the report above.
/--
[rcf.limits] settled: allocations between heartbeat checks, such as a kernel replay's, took the counter past the limit less the reserve; lowered it by
-/
#guard_msgs (trace, drop error, substring := true) in
set_option trace.rcf.limits true in
set_option maxHeartbeats 1000 in
example (a : ℝ) (_ha : a > 0) : ∀ x : ℝ, x ^ 1536 + a > 0 := by rcf

open Lean Meta Elab Tactic in
/-- Run `rcf` on `∀ a : ℝ, a > 0 → ∀ x : ℝ, x ^ 1536 + a > 0` in place of the main goal `True`,
and check that it fails after lowering the counter by more than the whole limit, not only past
the reserve. The traces it leaves are discarded. -/
private meta def overrun : TacticM Unit := do
  let main ← getMainGoal
  let goal ← withMainContext do
    mkFreshExprMVar (← elabTerm (← `(∀ a : ℝ, a > 0 → ∀ x : ℝ, x ^ 1536 + a > 0)) none)
  setGoals [goal.mvarId!]
  let limit := (← readThe Core.Context).maxHeartbeats
  let saved ← getTraceState
  let failed ← tryCatchRuntimeEx
      (do evalTactic (← `(tactic| intro a ha; rcf)); pure false) fun _ => pure true
  let traces ← (← getTraceState).traces.toList.mapM fun t => t.msg.toString
  setTraceState saved
  let lowered := traces.filterMap fun t =>
    if t.startsWith "[rcf.limits] settled: " then (t.splitOn "lowered it by ").getLast?.bind
      fun r => ((r.splitOn " ").headD "").toNat? else none
  unless failed && lowered.any (· > limit) do
    throwError "the replay did not overrun the limit: {lowered} against {limit}"
  main.assign (mkConst ``True.intro)
  setGoals []

-- The replay above takes the counter past the whole limit.
#guard_msgs in
set_option trace.rcf.limits true in
set_option maxHeartbeats 1000 in
example : True := by run_tac overrun

-- An ε-δ statement whose report Lean's bare heartbeat timeout replaced before the counter was
-- lowered: on the purified goal, `virtual_subst`'s replays overrun it.
/--
error: rcf: no method proved the goal; 1 attempt ran out of heartbeats.
  virtual_subst  unsupported polynomial expression: `abs` is not a polynomial operation
                   |x - a|
  cad            unsupported polynomial expression: `abs` is not a polynomial operation
                   |x - a|
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 3
  psatz          not applicable: it needs one block of `∀` quantifiers
  nra            not applicable: it needs one block of quantifiers that are all `∀` or all `∃`
After purification (|·|, max and min under binders expanded in 2 steps):
  psatz          not applicable: it needs one block of `∀` quantifiers
  virtual_subst  stopped at maxHeartbeats 2000, in virtual_subst
  nra            not applicable: it needs one block of quantifiers that are all `∀` or all `∃`
  cad            not tried: this call's maxHeartbeats was spent before it
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
example (a : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ, |x - a| < δ → |x ^ 2 - a ^ 2| < ε := by rcf

open Lean Meta Elab Tactic in
/-- Close the main goal, `True`, after a kernel check of `(List.range 20000).length = 20000`, with
the kernel's own limit raised so that it accepts. Its allocations exceed a limit of `1000`. -/
private meta def heavyReplay : TacticM Unit := do
  let n := mkNatLit 20000
  let ty ← mkEq (← mkAppM ``List.length #[← mkAppM ``List.range #[n]]) n
  let e ← mkExpectedTypeHint (← mkEqRefl n) ty
  if (← withOptions (maxHeartbeats.set · 1000000) (Hex.Reflect.kernelVerdict e)).isSome then
    throwError "the kernel rejected the replay"
  -- The precondition of the test: the replay took the counter past the stage's limit.
  let ctx ← readThe Core.Context
  unless (← IO.getNumHeartbeats) - ctx.initHeartbeats > ctx.maxHeartbeats do
    throwError "the replay did not overrun the stage's limit"
  (← getMainGoal).assign (mkConst ``True.intro)

open Lean Elab Tactic in
/-- `heavyReplay` as a stage (`capped`), and a check that the stage left the counter within the
limit, where the replay alone took it far past. -/
private meta def heavyStage : TacticM Unit := do
  Hex.RealTactic.capped heavyReplay
  let ctx ← readThe Core.Context
  unless (← IO.getNumHeartbeats) - ctx.initHeartbeats ≤ ctx.maxHeartbeats do
    throwError "the stage left the counter past the limit"

/- A stage that succeeds after such an overrun leaves the counter settled too, so the steps after
it run. No `virtual_subst` proof reaches this: its replays are followed by the elaborator's own
checks, which stop the attempt. A kernel check run as a stage stands in for one. -/
set_option maxHeartbeats 1000 in
example : True ∧ True := by
  constructor
  · run_tac heavyStage
  · exact True.intro

/-! ## The dense-coefficients guard

`nra` and `cad` decline a goal whose dense coefficients exceed `Hex.Reflect.denseLimit` before
they search, and dispatch goes on past each decline. The guard follows `maxHeartbeats`, so the
report keeps its remedy and does not call it a fixed limit; under `maxHeartbeats 0` the limit is
the default's. Plain `rcf` dispatches this goal to `virtual_subst` (see #11988), so the tests
restrict the methods. -/

/--
error: rcf: no method proved the goal.
  nra  dense coefficients (uninterruptible-evaluation guard) exceeded: limit 200000000, requested 10000000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
  cad  dense coefficients (uninterruptible-evaluation guard) exceeded: limit 200000000, requested 10000000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
  not allowed by `methods`: univariate, psatz, virtual_subst
-/
#guard_msgs in
example : ∃ x y : ℝ, x ^ 10000000000 + y < 0 := by rcf (methods := [.nra, .cad])

/--
error: rcf: no method proved the goal.
  nra  dense coefficients (uninterruptible-evaluation guard) exceeded: limit 200000000, requested 10000000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
  cad  dense coefficients (uninterruptible-evaluation guard) exceeded: limit 200000000, requested 10000000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
  not allowed by `methods`: univariate, psatz, virtual_subst
-/
#guard_msgs in
set_option maxHeartbeats 0 in
example : ∃ x y : ℝ, x ^ 10000000000 + y < 0 := by rcf (methods := [.nra, .cad])

-- A single pinned method reports the guard directly; neither goal allocates its coefficients.

/--
error: nra: dense coefficients (uninterruptible-evaluation guard) exceeded: limit 200000000, requested 10000000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 10000000000 + y ^ 2 + 1 > 0 := by rcf (method := .nra)

/--
error: cad: dense coefficients (uninterruptible-evaluation guard) exceeded: limit 200000000, requested 10000000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
example : ∃ x y : ℝ, x ^ 10000000000 + y < 0 := by rcf (method := .cad)

-- Below the limit the same shape is proved.
example : ∃ x y : ℝ, x ^ 3 + y < 0 := by rcf (methods := [.nra, .cad])

/-! ## The projection-coefficients guard

`nra` and `cad` also decline a projection whose dense coefficients exceed the same limit before
it is factored, by the name `projection coefficients`. A goal that reaches a projection needs a
`maxHeartbeats` at which the limit is at least `3 · 10^6`, and every projection output of that
size comes from an input or factor whose factorization takes minutes, so the decline is tested
on the compiled searches (`conformance/HexCoveringsTheory/Conformance.lean`,
`conformance/HexCADTheory/Conformance.lean`); here the report's handling of it. Like the input
guard's, the reason ends with `Hex.Reflect.denseRemedy`, so the report keeps it and does not
call it a fixed limit. -/

/-- The report row of a failed `m` attempt with message `msg`, and its category. -/
private meta def rowOf (m : Method) (msg : String) : Lean.Elab.Command.CommandElabM Unit :=
  Lean.Elab.Command.liftCoreM do
    let row ← failedRow m (.error .missing msg) msg 0
    let ending := match row.ending with
      | .falsified => "falsified" | .heartbeats => "heartbeats" | .fixedLimit => "fixed limit"
      | .notReal => "not real" | .other => "other"
    Lean.logInfo m!"{row.label}  {row.text} [{ending}]"

private meta def projectionDecline (limit requested : Nat) : String :=
  s!"{Hex.Coverings.projectionName} exceeded: limit {limit}, requested {requested}; \
    {Hex.Reflect.denseRemedy}"

/--
info: nra  projection coefficients (uninterruptible-evaluation guard) exceeded: limit 3000000, requested 3000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000 [other]
-/
#guard_msgs in
run_cmd rowOf .nra s!"nra: failed: {projectionDecline 3000000 3000001}"

/--
info: cad  projection coefficients (uninterruptible-evaluation guard) exceeded: limit 10000000, requested 10000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000 [other]
-/
#guard_msgs in
run_cmd rowOf .cad s!"cad: failed: {projectionDecline 10000000 10000001}"

end Hex.RealTactic.ReportTests
