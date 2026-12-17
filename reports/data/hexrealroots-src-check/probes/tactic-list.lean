/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
-- Probe statement; the certificate `c` is `certD.txt` from `gen.lean`, pasted as
-- `noncomputable def c : IntTarskiCertificate := <literal>` after `import HexRealRoots`.
set_option maxHeartbeats 0 in
theorem t : TarskiCertificate.check Int.sign EndpointSigns.intDyadic () c.head c.queryPoly c.lower c.upper c.value c = true := by
  simp only [c, TarskiCertificate.check_eq, ← SignedRemainderChain.checkList_eq_check, SignedRemainderChain.checkList,
    ← Array.all_toList, Array.toList_range, Bool.and_eq_true]
  repeat' (any_goals (apply And.intro))
  all_goals decide +kernel
