/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
-- RootQuote replay probe; the certificate `c` is `certD.txt` from `gen.lean`, pasted as
-- `noncomputable def c : IntTarskiCertificate := <literal>` after the imports.
-- The baseline probe is this file without the final `run_meta`.
import HexRealRoots
import HexRealCoefficients.RootQuote
open Lean Meta Hex

noncomputable def reader : Except String Unit :=
  Hex.RCF.RealCoefficients.RootQuote.fromOption
    (if TarskiCertificate.check Int.sign EndpointSigns.intDyadic () c.head c.queryPoly c.lower c.upper
      c.value c = true then some () else none)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
run_meta do
  let .ok _ ← Hex.RCF.RealCoefficients.RootQuote.quote (mkConst ``reader)
    | throwError "quotation declined"
  logInfo m!"RootQuote replay accepted the d64 certificate"
