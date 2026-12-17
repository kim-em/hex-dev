"""Generate a kernel micro-bench of index-lookup encodings.

Usage: python3 gen.py F [skip-base] > K.lean; then `lake env lean K.lean` from a checkout.
Each #ktime line reports the median, minimum and all five raw kernel check times (us).
"""
import random
import sys

F = int(sys.argv[1])
SKIP_BASE = len(sys.argv) > 2
rnd = random.Random(F)


def poly(i):
    terms = [([rnd.randrange(4), rnd.randrange(4)], rnd.randrange(1, 9)) for _ in range(5)]
    terms.append(([i % 7, 0], i + 1))
    return "[" + ", ".join(f"([{a}, {b}], {c})" for (a, b), c in terms) + "]"


fam = "[" + ",\n  ".join(poly(i) for i in range(F)) + "]"
members = sorted(rnd.sample(range(F), F // 2))
queries = [rnd.randrange(F) for _ in range(F // 2)]

print(f"""import Lean
abbrev P := List (List Nat × Int)

def fam : List P := {fam}

def members : List Nat := {members}

def queries : List Nat := {queries}

def ok (f : P) : Bool := !f.isEmpty

/-! ### Baseline: `List` indexing per member. -/
def base (fam : List P) (ms : List Nat) : Bool :=
  ms.all fun g => match fam[g]? with
    | some f => ok f
    | none => false

/-! ### Trie on index bits. Index `0` is the root; `i + 1` goes left when `i` is even. -/
inductive T where
  | leaf
  | node (x : P) (l r : T)

def evens : List P → List P
  | [] => []
  | x :: rest => x :: odds rest
where
  odds : List P → List P
    | [] => []
    | _ :: rest => evens rest

def build : Nat → List P → T
  | 0, _ => .leaf
  | _ + 1, [] => .leaf
  | n + 1, x :: rest => .node x (build n (evens rest)) (build n (evens.odds rest))

def T.get? : T → Nat → Option P
  | .leaf, _ => none
  | .node x l r, i =>
    if i == 0 then some x
    else if (i - 1) % 2 == 0 then l.get? ((i - 1) / 2) else r.get? ((i - 1) / 2)

def trie (fam : List P) (ms : List Nat) : Bool :=
  let t := build (fam.length.log2 + 1) fam
  ms.all fun g => match t.get? g with
    | some f => ok f
    | none => false

/-! ### Ordered merge: one walk when the members are strictly increasing, else the baseline. -/
def walk : List Nat → Nat → List P → Bool
  | [], _, _ => true
  | _ :: _, _, [] => false
  | g :: gs, i, f :: fs =>
    if g == i then ok f && walk gs (i + 1) fs
    else if i < g then walk (g :: gs) (i + 1) fs
    else false

def sorted : List Nat → Bool
  | a :: b :: rest => a < b && sorted (b :: rest)
  | _ => true

def merge (fam : List P) (ms : List Nat) : Bool :=
  if sorted ms then walk ms 0 fam else base fam ms

/-! ### Zip: a membership mask aligned with the family. -/
def mask : List Nat → Nat → Nat → List Bool
  | _, _, 0 => []
  | [], _, n + 1 => List.replicate (n + 1) false
  | g :: gs, i, n + 1 => if g == i then true :: mask gs (i + 1) n else false :: mask (g :: gs) (i + 1) n

def zip (fam : List P) (ms : List Nat) : Bool :=
  sorted ms && (ms.getLast?.all (· < fam.length)) &&
    ((fam.zip (mask ms 0 fam.length)).all fun (f, b) => !b || ok f)


/-! ### Sort, then merge: a fuel-bounded merge sort of the queries, then one walk that keeps duplicates. -/
def mergeL : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys => if x ≤ y then x :: mergeL n xs (y :: ys) else y :: mergeL n (x :: xs) ys

def splitL : List Nat → List Nat × List Nat
  | a :: b :: rest => let p := splitL rest; (a :: p.1, b :: p.2)
  | xs => (xs, [])

def msort : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | n + 1, xs => let p := splitL xs; mergeL xs.length (msort n p.1) (msort n p.2)

def walkDup : Nat → List Nat → Nat → List P → Bool
  | 0, _, _, _ => false
  | _ + 1, [], _, _ => true
  | _ + 1, _ :: _, _, [] => false
  | n + 1, g :: gs, i, f :: fs =>
    if g == i then ok f && walkDup n gs i (f :: fs)
    else if i < g then walkDup n (g :: gs) (i + 1) fs
    else false

def sortMerge (fam : List P) (ms : List Nat) : Bool :=
  walkDup (ms.length + fam.length + 1) (msort ms.length ms) 0 fam

set_option maxRecDepth 100000

open Lean Elab Command Meta in
elab "#ktime " name:str e:term : command => do
  let ty ← liftTermElabM do
    let v ← Term.elabTermEnsuringType e (mkConst ``Bool)
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    mkEq v (mkConst ``Bool.true)
  let env ← getEnv
  let mut ts : Array Nat := #[]
  for i in [0:5] do
    let decl := Declaration.thmDecl {{
      name := Name.mkSimple s!"__k{{name.getString}}{{i}}", levelParams := [], type := ty
      value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) }}
    let t0 ← IO.monoNanosNow
    match env.addDeclCore 0 (100000 : Nat).toUSize decl none (doCheck := true) with
    | .ok _ => pure ()
    | .error e => throwError m!"kernel rejected {{name.getString}}: {{e.toMessageData {{}}}}"
    let t1 ← IO.monoNanosNow
    ts := ts.push (t1 - t0)
  let s := ts.qsort (· < ·)
  logInfo m!"KTIME {{name.getString}} F={F} median_us={{s[2]! / 1000}} min_us={{s[0]! / 1000}} raw_us={{ts.toList.map (· / 1000)}}"

{"" if SKIP_BASE else '#ktime \"set-base\" (base fam members)'}
#ktime "set-trie" (trie fam members)
#ktime "set-merge" (merge fam members)
#ktime "set-zip" (zip fam members)
{"" if SKIP_BASE else '#ktime \"rand-base\" (base fam queries)'}
#ktime "rand-trie" (trie fam queries)
{"" if SKIP_BASE else '#ktime \"rand-merge\" (merge fam queries)'}
#ktime "rand-sortmerge" (sortMerge fam queries)
#ktime "set-sortmerge" (sortMerge fam members)
"""
)
