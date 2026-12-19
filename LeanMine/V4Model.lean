import Lean
import LeanMine.Types
import LeanMine.V2
import LeanMine.V4


namespace LeanMine

/-- The float m * 2^e, exact for m < 2^53 (`Nat.toFloat` and `Float.scaleB` exist in every
toolchain the benchmarks use). -/
def fexact (m : Nat) (e : Int) : Float := Float.scaleB m.toFloat e

def acklamA : Array Float := #[(-(fexact 5586832190211365 (-47))), (fexact 7773849738544027 (-45)), (-(fexact 4854185690741657 (-44))), (fexact 4868030623072283 (-45)), (-(fexact 8631373321505741 (-48))), (fexact 5644425088160889 (-51))]
def acklamB : Array Float := #[(-(fexact 1916707330064689 (-45))), (fexact 5685296208298615 (-45)), (-(fexact 2739085420620905 (-44))), (fexact 2350362213479647 (-45)), (-(fexact 3738179530800147 (-48)))]
def acklamC : Array Float := #[(-(fexact 280480365827711 (-55))), (-(fexact 725972284149815 (-51))), (-(fexact 675753380152043 (-48))), (-(fexact 5741348705591077 (-51))), (fexact 4925433949343175 (-50)), (fexact 3308078554408913 (-50))]
def acklamD : Array Float := #[(fexact 2243785772443637 (-58)), (fexact 1452262842319065 (-52)), (fexact 2752976297227019 (-50)), (fexact 8454176725381401 (-51))]
def acklamLo : Float := (fexact 3494793310839505 (-57))
def acklamHi : Float := (fexact 8788774672813523 (-53))
def puTol : Float := (fexact 4951760157141521 (-92))

/-- Inverse standard normal CDF (Acklam), as `models4.inv_norm`. -/
def invNorm (p : Float) : Float :=
  let a := acklamA
  let b := acklamB
  let c := acklamC
  let d := acklamD
  if p < acklamLo then
    let q := Float.sqrt ((-2.0) * Float.log p)
    (((((c[0]! * q + c[1]!) * q + c[2]!) * q + c[3]!) * q + c[4]!) * q + c[5]!) /
      ((((d[0]! * q + d[1]!) * q + d[2]!) * q + d[3]!) * q + 1.0)
  else if p > acklamHi then
    let q := Float.sqrt ((-2.0) * Float.log (1.0 - p))
    (-(((((c[0]! * q + c[1]!) * q + c[2]!) * q + c[3]!) * q + c[4]!) * q + c[5]!)) /
      ((((d[0]! * q + d[1]!) * q + d[2]!) * q + d[3]!) * q + 1.0)
  else
    let q := p - 0.5
    let r := q * q
    (((((a[0]! * r + a[1]!) * r + a[2]!) * r + a[3]!) * r + a[4]!) * r + a[5]!) * q /
      (((((b[0]! * r + b[1]!) * r + b[2]!) * r + b[3]!) * r + b[4]!) * r + 1.0)

/-- Gaussian rank, as `models4.gauss_rank`: mid-ranks of ties, then `invNorm ((r - 0.5) / n)`. -/
def gaussRank (v : Array Float) : Array Float := Id.run do
  let n := v.size
  if n == 0 then return #[]
  let order := (Array.range n).qsort fun i j => v[i]! < v[j]! || (v[i]! == v[j]! && i < j)
  let mut ranks : Array Float := Array.replicate n 0.0
  let mut i := 0
  while i < n do
    let mut j := i
    while j + 1 < n && v[order[j + 1]!]! == v[order[i]!]! do
      j := j + 1
    let r := (i + j).toFloat / 2.0 + 1.0
    for k in [i:j + 1] do
      ranks := ranks.set! order[k]! r
    i := j + 1
  return ranks.map fun r => invNorm ((r - 0.5) / n.toFloat)

/-- Gaussian elimination with partial pivoting (first maximum), as `feat4.solve`. -/
def solveGauss (A : Array (Array Float)) (b : Array Float) : Array Float := Id.run do
  let n := b.size
  let mut M : Array (Array Float) := (Array.range n).map fun i => A[i]!.push b[i]!
  for c in [:n] do
    let mut p := c
    let mut best := Float.abs M[c]![c]!
    for r in [c + 1:n] do
      if Float.abs M[r]![c]! > best then
        p := r
        best := Float.abs M[r]![c]!
    let rc := M[c]!
    let rp := M[p]!
    M := (M.set! c rp).set! p rc
    let piv := M[c]![c]!
    for r in [c + 1:n] do
      let f := M[r]![c]! / piv
      if f != 0.0 then
        let rowc := M[c]!
        let mut rowr := M[r]!
        for k in [c:n + 1] do
          rowr := rowr.set! k (rowr[k]! - f * rowc[k]!)
        M := M.set! r rowr
  let mut x : Array Float := Array.replicate n 0.0
  for cc in [:n] do
    let c := n - 1 - cc
    let mut acc := M[c]![n]!
    for k in [c + 1:n] do
      acc := acc - M[c]![k]! * x[k]!
    x := x.set! c (acc / M[c]![c]!)
  return x

/-- Logistic regression (unpenalised intercept, penalty 1/2 |w|^2 on the summed log-loss) by
Newton's method, as `feat4.pu_fit`. Returns `#[b, w_1, ..., w_d]`. -/
def puFit (X : Array (Array Float)) (y : Array Float) (iters : Nat := 50) : Array Float := Id.run do
  let lam := 1.0
  let n := X.size
  let D := (if n > 0 then X[0]!.size else 0) + 1
  let mut beta : Array Float := Array.replicate D 0.0
  for _ in [:iters] do
    let mut g : Array Float := Array.replicate D 0.0
    let mut H : Array (Array Float) := Array.replicate D (Array.replicate D 0.0)
    for i in [:n] do
      let a := #[1.0] ++ X[i]!
      let mut z := 0.0
      for j in [:D] do
        z := z + a[j]! * beta[j]!
      let pr := 1.0 / (1.0 + Float.exp (-z))
      let r := pr - y[i]!
      let wt := pr * (1.0 - pr)
      for j in [:D] do
        g := g.set! j (g[j]! + a[j]! * r)
        let aj := a[j]! * wt
        let mut row := H[j]!
        for k in [j:D] do
          row := row.set! k (row[k]! + aj * a[k]!)
        H := H.set! j row
    for j in [1:D] do
      g := g.set! j (g[j]! + lam * beta[j]!)
      let row := H[j]!
      H := H.set! j (row.set! j (row[j]! + lam))
    for j in [:D] do
      for k in [:j] do
        let v := H[k]![j]!
        let row := H[j]!
        H := H.set! j (row.set! k v)
    let step := solveGauss H g
    beta := (Array.range D).map fun j => beta[j]! - step[j]!
    let mx := step.foldl (fun m v => if Float.abs v > m then Float.abs v else m) 0.0
    if mx < puTol then break
  return beta

/-- A depth-2 tree node below the root: a leaf value, or a split with two leaf values. -/
inductive V4Node where
  | leaf (v : Float)
  | split (f : Nat) (t : Float) (le gt : Float)
  deriving Inhabited

/-- One boosted tree with its learning rate: split on column `f` at `t` (`≤` goes left). -/
structure V4Tree where
  lr : Float
  f : Nat
  t : Float
  left : V4Node
  right : V4Node
  deriving Inhabited

/-- A frozen v4 model over named, normalised columns. `kind` is "lin" (`w`, `b`) or "tree"
(`b0`, `trees`); `soft` drops the folder tier from the ordering (the tier is then a column). -/
structure V4Model where
  name : String
  kind : String
  cols : Array String
  soft : Bool := false
  w : Array Float := #[]
  b : Float := 0.0
  b0 : Float := 0.0
  trees : Array V4Tree := #[]
  deriving Inhabited

def V4Node.value (x : Array Float) : V4Node → Float
  | .leaf v => v
  | .split f t a b => if x[f]! <= t then a else b

def V4Tree.value (x : Array Float) (tr : V4Tree) : Float :=
  if x[tr.f]! <= tr.t then tr.left.value x else tr.right.value x

def V4Model.score (m : V4Model) (x : Array Float) : Float :=
  if m.kind == "lin" then Id.run do
    let mut acc := 0.0
    for j in [:m.w.size] do
      acc := acc + m.w[j]! * x[j]!
    return acc + m.b
  else
    m.trees.foldl (fun s tr => s + tr.lr * tr.value x) m.b0

/-- `a[i][j]`, or 0.0 when out of range. Written without an empty-array default on purpose: compilers
before the new code generator hoist `(#[] : Array Float).getD 0 0.0` out of a branch that never runs
into a module initializer, which then reads index 0 of an empty array at startup. -/
def at2 (a : Array (Array Float)) (i j : Nat) : Float :=
  match a[i]? with
  | some r => r.getD j 0.0
  | none => 0.0

/-- `m[k][j]`, or 0.0 when absent (see `at2`). -/
def atMap (m : Std.HashMap String (Array Float)) (k : String) (j : Nat) : Float :=
  match m.get? k with
  | some r => r.getD j 0.0
  | none => 0.0

/-- Columns of S1 (v2's z-features) and the inputs of the PU score, in `feat4`'s order. -/
def v4S1Cols : Array String :=
  #["standalone_z", "portable", "name_sibling_z", "mathlib_cos", "n_inst", "proof_nodes"]
def v4PuInCols : Array String :=
  #["last_len", "n_parts", "n_consts", "ns_in_ml", "ns_ml_count", "ns_new", "ns_proj_count", "dir_in_ml",
    "suffix_len", "leaf_basic", "mod_mean_v2", "mod_max_v2", "mod_size", "n_ulevels", "n_concrete",
    "n_inst_tvar", "has_simp", "has_doc"]

/-- Every normalised column of the project (S1, S2, and S3 when given), keyed by name; `tier` and
`has_folder` stay raw. `flags`: (`@[simp]`, docstring) per theorem; `s3`: S3 columns per theorem. -/
def v4Columns (thms : Array ThmRecord) (v2z : Array (Array Float)) (raw : Array (Array Float))
    (flags : Std.HashMap String (Bool × Bool)) (s3cols : Array String)
    (s3 : Std.HashMap String (Array Float)) : Std.HashMap String (Array Float) := Id.run do
  let n := thms.size
  let mut vals : Std.HashMap String (Array Float) := {}
  let z := fun (i j : Nat) => at2 v2z i j
  vals := vals.insert "standalone_z" ((Array.range n).map fun i => z i 0)
  vals := vals.insert "portable" ((Array.range n).map fun i => (z i 1 + z i 2) / 2.0)
  vals := vals.insert "name_sibling_z" ((Array.range n).map fun i => z i 3)
  vals := vals.insert "mathlib_cos" ((Array.range n).map fun i => z i 4)
  vals := vals.insert "n_inst" ((Array.range n).map fun i => z i 5)
  vals := vals.insert "proof_nodes" ((Array.range n).map fun i => z i 6)
  for j in [:v4Cols.size] do
    vals := vals.insert v4Cols[j]! ((Array.range n).map fun i => at2 raw i j)
  vals := vals.insert "has_simp" (thms.map fun t => if (flags.getD t.name (false, false)).1 then 1.0 else 0.0)
  vals := vals.insert "has_doc" (thms.map fun t => if (flags.getD t.name (false, false)).2 then 1.0 else 0.0)
  for j in [:s3cols.size] do
    vals := vals.insert s3cols[j]! (thms.map fun t => atMap s3 t.name j)
  let mut G : Std.HashMap String (Array Float) := {}
  for (c, v) in vals.toList do
    G := G.insert c (gaussRank v)
  -- g. the positive-unlabelled score: inputs S1 and a-f, label "in an upstreaming folder"
  let inF := thms.map fun t => isUpstreamFolderModule t.mod
  let pu : Array Float :=
    if !inF.any id then Array.replicate n 0.0 else Id.run do
      let cols := (v4S1Cols ++ v4PuInCols).filter fun c => G.contains c
      let X := (Array.range n).map fun i => cols.map fun c => atMap G c i
      let beta := puFit X (inF.map fun b => if b then 1.0 else 0.0)
      return X.map fun row => Id.run do
        let mut acc := beta[0]!
        for j in [:row.size] do
          acc := acc + beta[j + 1]! * row[j]!
        return acc
  G := G.insert "pu_score" (gaussRank pu)
  let hasF := if inF.any id then 1.0 else 0.0
  G := G.insert "tier" (thms.map fun t => (folderTier t).toFloat)
  G := G.insert "has_folder" (Array.replicate n hasF)
  return G

/-- Scores of every theorem under model `m` (columns in `m.cols` order). -/
def v4Scores (m : V4Model) (G : Std.HashMap String (Array Float)) (n : Nat) : Array Float :=
  (Array.range n).map fun i => m.score (m.cols.map fun c => atMap G c i)

/-- v4 ranking, as `models4.order`: covered theorems last, then the folder tier (unless `soft` or
the project has no folder), then glue last, then the score, then the name (both descending). -/
def rankV4 (thms : Array ThmRecord) (verdicts : Std.HashMap String MetaMVerdict) (scores : Array Float)
    (soft : Bool) : Array Nat :=
  let hasF := thms.any (fun t => isUpstreamFolderModule t.mod)
  let tierOf := fun (t : ThmRecord) => if soft || !hasF then 0 else folderTier t
  (Array.range thms.size).qsort fun a b =>
    let ta := thms[a]!
    let tb := thms[b]!
    let ca := if (verdicts.getD ta.name {}).isSubsumedV2 then 0 else 1
    let cb := if (verdicts.getD tb.name {}).isSubsumedV2 then 0 else 1
    if ca != cb then ca > cb
    else if tierOf ta != tierOf tb then tierOf ta > tierOf tb
    else
      let ga := if ta.isGlue then 0 else 1
      let gb := if tb.isGlue then 0 else 1
      if ga != gb then ga > gb
      else if scores[a]! != scores[b]! then scores[a]! > scores[b]!
      else ta.name > tb.name

/-- An exact dumped float `<mantissa>p<exponent>` (see `exactFloatStr`), or an integer. -/
def parseExactFloat (s : String) : Float :=
  match s.splitOn "p" with
  | [m, e] =>
    let mi := m.toInt?.getD 0
    let ei := e.toInt?.getD 0
    let v := fexact mi.natAbs ei
    if mi < 0 then -v else v
  | _ => match s.toInt? with
    | some i => if i < 0 then -(i.natAbs.toFloat) else i.natAbs.toFloat
    | none => 0.0

/-- S3 inputs (v4H): a TSV with a header `name<TAB>col...` and exact floats. -/
def readV4S3 (path : String) : IO (Array String × Std.HashMap String (Array Float)) := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let header := (lines.headD "").splitOn "\t"
  let cols := (header.drop 1).toArray
  let mut out : Std.HashMap String (Array Float) := {}
  for ln in lines.drop 1 do
    let xs := ln.splitOn "\t"
    if xs.length == header.length then
      out := out.insert xs.head! ((xs.drop 1).toArray.map parseExactFloat)
  return (cols, out)

end LeanMine
