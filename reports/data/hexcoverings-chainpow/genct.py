# Writes ct/ct_<fam>_D16.lean: compiled timings (HexCoverings is precompiled) of the checks on
# W22p-u's F1 (lin) / F2 (quad) inputs. Each round times, in order: `Chain.check` (packed,
# pure), `Kron.check` at the canonical point (pure), `Chain.certify` (the `Id` instance of
# `certifyM`, with the ticked checks on arm B), `checkFor` of the packed witness, and
# `checkFor` of the point witness.
import sys
B = ""
LC = {"lin": "[((1, 0), 1), ((0, 1), 1), ((0, 0), 1)]",
      "quad": "[((2, 0), 1), ((1, 1), 1), ((0, 2), 1), ((1, 0), 1), ((0, 1), 1), ((0, 0), 1)]"}
R = int(sys.argv[1]) if len(sys.argv) > 1 else 15
for fam, lc in LC.items():
    d = 16
    s = f"""import HexCoverings
open Hex Hex.RealFormula Hex.Coverings Hex.Coverings.Chain

def mono (a b : Nat) : Mono 2 := ⟨#[a, b], rfl⟩
def P (ts : List ((Nat × Nat) × Int)) : Poly 2 := MvPoly.ofTerms (ts.map fun ((a, b), c) => (mono a b, c))
def f (D : Nat) : DensePoly (Poly 2) := DensePoly.ofList ([P [((0, 1), 1)], P [((1, 0), 1)]] ++ List.replicate (D - 2) 0 ++ [1])
def g (_D : Nat) : DensePoly (Poly 2) := DensePoly.ofList [1, 1, P {lc}]

@[noinline] def tm (act : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := act ()
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)

def main : IO Unit := do
  let D ← (IO.mkRef {d}) >>= (·.get)
  let f := f D
  let g := g D
  let cf := coeffLists f
  let cg := coeffLists g
  let cert := produce f g
  let pt := Kron.pointFor 2 cf cg cert
  let wp : Witness := ⟨cf, cg, cert, none⟩
  let wk : Witness := ⟨cf, cg, cert, some pt⟩
  for r in [0:{R}] do
    let (a, ta) ← tm fun _ => Chain.check 2 cf cg cert
    let (b, tb) ← tm fun _ => Kron.check 2 pt cf cg cert
    let (c, tc) ← tm fun _ => certify f g
    let (d, td) ← tm fun _ => checkFor 2 wp cf cg
    let (e, te) ← tm fun _ => checkFor 2 wk cf cg
    IO.println ("{{" ++ s!"\\"fam\\":\\"{fam}\\",\\"D\\":{d},\\"round\\":{{r}},\\"chain_check_ns\\":{{ta}},\\"kron_check_ns\\":{{tb}},\\"certify_ns\\":{{tc}},\\"checkFor_packed_ns\\":{{td}},\\"checkFor_point_ns\\":{{te}},\\"ok\\":{{a.isSome && b.isSome && c.1.isSome && d.isSome && e.isSome}}" ++ "}}")

#eval main
"""
    open(B + f"ct/ct_{fam}_D{d}.lean", "w").write(s)
