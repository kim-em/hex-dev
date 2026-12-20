/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import KernelReplay.FiniteTower
public import HexRealClosureTheory.NativeValues

public section

/-!
# Opaque runtime locals in `NativeValues.prepare`

`NativeValues.prepare` keeps a closed stored operand and rejects an opaque runtime local of the
same type, alone or under a polynomial constructor.
-/

namespace Hex.RealClosure.Algebraic.KernelReplay.PreparedValues
open FiniteTower

open Lean Meta in
run_meta do
  let owners := #[mkConst ``first]
  let closed := mkConst ``generator
  unless (← NativeValues.prepare owners closed) == closed do
    throwError "closed operand was changed"
  withLocalDeclD `x (← inferType closed) fun x => do
    for input in #[x, ← mkAppM ``DensePoly.C #[x]] do
      let rejected ← try
          discard <| NativeValues.prepare owners input
          pure false
        catch error =>
          pure ((← error.toMessageData.toString).startsWith "native value input contains")
      unless rejected do throwError "opaque runtime local was not rejected: {input}"

end Hex.RealClosure.Algebraic.KernelReplay.PreparedValues
