import Lean
import LeanMine.Types

namespace LeanMine

/-- Exact boilerplate stopword set matching `tiled_matrix_driver.py` bit-for-bit. -/
def boilerplateSet : Std.HashSet String :=
  let words : Array String := #[
    "Eq", "Ne", "Iff", "And", "Or", "Not", "Exists", "True", "False", "Subtype",
    "Nat", "Int", "Bool", "Prop", "Type", "Sort", "OfNat", "ofNat", "Zero", "zero",
    "One", "one", "HAdd", "hAdd", "HMul", "hMul", "HSub", "hSub", "HDiv", "hDiv",
    "HPow", "hPow", "Neg", "neg", "Inv", "inv", "LE", "le", "LT", "lt", "GE", "ge",
    "GT", "gt", "Membership", "mem", "HasSubset", "Subset", "Set", "SetLike", "coe",
    "DFunLike", "FunLike", "Coe", "CoeTC", "CoeFun", "DecidableEq", "Decidable",
    "Inhabited", "Nonempty", "Fintype", "Add", "Mul", "Sub", "Div", "Pow", "HSMul",
    "hSMul", "SMul", "Injective", "Surjective", "Bijective", "Fin", "Finset", "List",
    "Option", "Prod", "Sigma", "anonymous", "dec", "decEq", "propDecidable", "cast",
    "natCast", "intCast", "rfl", "AutoParam", "optParam", "outParam", "PUnit", "Unit",
    "forall", "fun", "let", "in", "by", "have", "show", "where", "if", "then", "else",
    "match", "with", "do", "return", "sorry", "admit", "true", "false", "Function",
    "Classical", "Lean", "Mathlib", "New", "Lib", "LayerA", "Probe", "SigMiner",
    "toFun", "invFun", "left_inv", "right_inv", "val", "mk", "def", "theorem", "lemma",
    "noncomputable", "private", "protected", "scoped", "local", "instance", "abbrev",
    "structure", "class", "inductive", "section", "namespace", "end", "open", "variable",
    "import", "set_option", "attribute", "isUnit", "IsUnit", "NeZero", "CommRing", "Ring",
    "Field", "CommGroup", "Group", "AddCommGroup", "AddGroup", "Monoid", "AddMonoid",
    "Semiring", "CommSemiring", "Module", "Algebra", "Finite", "CharZero", "IsDomain",
    "IntegralDomain", "Nontrivial", "IsCommutative", "Associative", "IsScalarTower",
    "SMulCommClass", "FaithfulSMul", "TopologicalSpace", "Continuous", "Measurable",
    "NormedField", "Valued", "Subgroup", "AddSubgroup", "Submonoid", "AddSubmonoid",
    "Submodule", "Ideal", "MonoidHom", "AddMonoidHom", "RingHom", "AlgHom", "LinearMap",
    "Equiv", "Semigroup", "AddSemigroup", "CommMonoid", "AddCommMonoid", "CommSemigroup",
    "AddCommSemigroup", "Magma", "AddMagma", "CommMagma", "AddCommMagma", "MulOneClass",
    "AddZeroClass", "MulZeroClass", "Distrib", "LeftDistribClass", "RightDistribClass",
    "NonUnitalNonAssocSemiring", "NonAssocSemiring", "NonUnitalSemiring", "NonUnitalRing",
    "NonAssocRing", "NonUnitalNonAssocRing", "DivisionRing", "DivisionSemiring",
    "GroupWithZero", "CommGroupWithZero", "MonoidWithZero", "CancelMonoidWithZero",
    "ZeroLEOneClass", "Preorder", "PartialOrder", "LinearOrder", "IsOrderedAddMonoid",
    "SubNegMonoid", "InvolutiveNeg", "DivInvMonoid", "InvolutiveInv", "AddAction",
    "MulAction", "DistribMulAction", "MulDistribMulAction", "SMulZeroClass",
    "SMulWithZero", "DistribSMul", "IsLeftCancelMulZero", "IsRightCancelMulZero",
    "NoZeroDivisors", "CancelCommMonoidWithZero", "HasDistribNeg", "SubNegZeroMonoid",
    "AddMonoidWithOne", "AddCommMonoidWithOne", "AddGroupWithOne", "AddCommGroupWithOne",
    "NatCast", "IntCast", "RatCast", "NNRatCast", "SeminormedAddCommGroup",
    "NormedAddCommGroup", "NormedSpace", "NormedRing", "NormedCommRing", "NormedAlgebra",
    "MetricSpace", "PseudoMetricSpace", "UniformSpace", "EMetricSpace", "PseudoEMetricSpace",
    "Bornology", "Dist", "EDist", "Norm", "NNNorm", "ENNNorm", "Real", "Complex", "NNReal",
    "ENNReal", "Rat", "Order", "Filter", "Topology", "MeasureTheory", "CategoryTheory",
    "AlgebraicGeometry", "RingTheory", "LinearAlgebra", "NumberTheory", "Analysis",
    "Combinatorics", "Data", "Logic", "Init", "Std", "Batteries", "GroundTheory",
    "CompanionTheory", "ReciprocityTheory", "Development", "Formalism", "LateralTheory",
    "GlobalTheory", "FunctorialResolution", "ChartRestriction"
  ]
  words.foldl (fun s w => s.insert w) {}

/-- Exact token cleanliness filter matching `is_clean_token` in `tiled_matrix_driver.py`. -/
def isCleanToken (tok : String) : Bool :=
  if tok.length <= 2 then false
  else if boilerplateSet.contains tok then false
  else if tok.startsWith "inst" || tok.startsWith "mk_" || tok.startsWith "_private" ||
          tok.startsWith "_proof" || tok.startsWith "eq_" || tok.startsWith "h_" then false
  else if tok.startsWith "to" then
    match tok.toList with
    | _ :: _ :: c :: _ => !c.isUpper
    | _                => true
  else true

def lastSegment (s : String) : String :=
  match (s.splitOn ".").reverse with
  | h :: _ => h
  | []     => s

/-- Exact token extractor matching `tokens_from_olean_consts` in `tiled_matrix_driver.py`. -/
def tokensFromConsts (consts : Array String) (fullConst : Bool := true) : Array String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for c in consts do
    if c.isEmpty then continue
    if fullConst then
      let leaf := lastSegment c
      if isCleanToken leaf &&
         !c.startsWith "Lean." && !c.startsWith "Init." && !c.startsWith "Std." then
        if !seen.contains c then
          seen := seen.insert c
          out := out.push c
    else
      let parts := c.splitOn "."
      let tail := parts.reverse.take 2
      for p in tail do
        if isCleanToken p && !seen.contains p then
          seen := seen.insert p
          out := out.push p
  return out

/-- Pure-Lean sparse inverted index for `concl ⊗ consts` IDF-weighted cosine similarity. -/
structure SparseIndex where
  names    : Array String
  conclIds : Array Nat
  conclMap : Std.HashMap String Nat
  idf      : Std.HashMap String Float
  inv      : Std.HashMap String (Array (Nat × Float))
  deriving Inhabited

/-- Build a `concl ⊗ consts` inverted index over `TargetRecord`s (Stage 1). -/
def buildTargetIndex (targets : Array TargetRecord) (fullConst : Bool := true) (maxDfPct : Nat := 15) :
    SparseIndex := Id.run do
  let N := targets.size
  let mut names : Array String := Array.mkEmpty N
  let mut conclIds : Array Nat := Array.mkEmpty N
  let mut conclMap : Std.HashMap String Nat := {}
  let mut toksPerDoc : Array (Array String) := Array.mkEmpty N
  let mut df : Std.HashMap String Nat := {}
  for t in targets do
    names := names.push t.name
    let mut cid : Nat := 0
    match conclMap.get? t.concl with
    | some id => cid := id
    | none    =>
      cid := conclMap.size
      conclMap := conclMap.insert t.concl cid
    conclIds := conclIds.push cid
    let tl := tokensFromConsts t.consts fullConst
    toksPerDoc := toksPerDoc.push tl
    for tok in tl do
      df := df.insert tok (df.getD tok 0 + 1)
  let maxDf := (maxDfPct * N) / 100
  let nF := Float.ofNat N
  let mut idf : Std.HashMap String Float := {}
  for (tok, cnt) in df.toList do
    if cnt >= 1 && cnt <= maxDf then
      let w := Float.log ((nF + 1.0) / (Float.ofNat cnt + 1.0)) + 1.0
      idf := idf.insert tok w
  let mut inv : Std.HashMap String (Array (Nat × Float)) := {}
  for i in [:N] do
    let tl := toksPerDoc[i]!
    let mut n2 : Float := 0.0
    let mut ws : Array (String × Float) := #[]
    for tok in tl do
      match idf.get? tok with
      | some w =>
        ws := ws.push (tok, w)
        n2 := n2 + w * w
      | none => pure ()
    if n2 > 0.0 then
      let invN := 1.0 / Float.sqrt n2
      for (tok, w) in ws do
        let arr := inv.getD tok #[]
        inv := inv.insert tok (arr.push (i, w * invN))
  return { names, conclIds, conclMap, idf, inv }

/-- Worker helper: run Stage-1 sparse `concl ⊗ consts` query on a contiguous slice `[lo, hi)`. -/
private def querySliceConclOuter (idx : SparseIndex) (thms : Array ThmRecord)
    (lo hi topk : Nat) (fullConst : Bool) : Array Stage1Hit := Id.run do
  let N := idx.names.size
  let mut acc : Array Float := Array.replicate N 0.0
  let mut out : Array Stage1Hit := Array.mkEmpty (hi - lo)
  for qIdx in [lo:hi] do
    let t := thms[qIdx]!
    let tl := tokensFromConsts t.consts fullConst
    let mut qws : Array (String × Float) := #[]
    let mut n2 : Float := 0.0
    for tok in tl do
      match idx.idf.get? tok with
      | some w =>
        qws := qws.push (tok, w)
        n2 := n2 + w * w
      | none => pure ()
    if n2 <= 0.0 then
      out := out.push { bestConclCos := 0.0, bestRawCos := 0.0, topTargets := #[] }
    else
      let invN := 1.0 / Float.sqrt n2
      let mut touched : Array Nat := #[]
      for (tok, w) in qws do
        let qw := w * invN
        match idx.inv.get? tok with
        | some postings =>
          for (j, dv) in postings do
            let prev := acc[j]!
            if prev == 0.0 then
              touched := touched.push j
            acc := acc.set! j (prev + qw * dv)
        | none => pure ()
      let mut bestRaw : Float := 0.0
      let qcidOpt := if t.concl.isEmpty then none else idx.conclMap.get? t.concl
      let mut conclMatches : Array (Float × Nat) := #[]
      for j in touched do
        let v := acc[j]!
        if v > bestRaw then bestRaw := v
        match qcidOpt with
        | some qcid =>
          if idx.conclIds[j]! == qcid && v > 0.0 then
            conclMatches := conclMatches.push (v, j)
        | none => pure ()
        acc := acc.set! j 0.0
      let sorted := conclMatches.qsort (fun a b => if a.1 == b.1 then a.2 < b.2 else a.1 > b.1)
      let k := min topk sorted.size
      let mut topNames : Array String := Array.mkEmpty k
      for r in [:k] do
        topNames := topNames.push idx.names[sorted[r]!.2]!
      let bestCo := if k > 0 then sorted[0]!.1 else 0.0
      out := out.push { bestConclCos := bestCo, bestRawCos := bestRaw, topTargets := topNames }
  return out

/--
Stage-1 sparse `concl ⊗ consts` query batch over all project theorems using
native Lean 4 `Task.spawn` parallelism (`nThreads` dedicated workers) and reusable
touched-index accumulators (100% bit-for-bit identical across thread counts).
-/
def queryBatchConclOuter (idx : SparseIndex) (thms : Array ThmRecord)
    (topk : Nat := 12) (fullConst : Bool := true) (nThreads : Nat := 1) : Array Stage1Hit := Id.run do
  let N := idx.names.size
  if N == 0 || thms.isEmpty then
    return thms.map (fun _ => { bestConclCos := 0.0, bestRawCos := 0.0, topTargets := #[] })
  let nt := max 1 (min nThreads thms.size)
  if nt <= 1 then
    return querySliceConclOuter idx thms 0 thms.size topk fullConst
  let chunkSz := (thms.size + nt - 1) / nt
  let mut tasks : Array (Task (Array Stage1Hit)) := Array.mkEmpty nt
  for tid in [:nt] do
    let lo := tid * chunkSz
    let hi := min thms.size (lo + chunkSz)
    if lo < hi then
      let task := Task.spawn (prio := .dedicated) fun () =>
        querySliceConclOuter idx thms lo hi topk fullConst
      tasks := tasks.push task
  let mut out : Array Stage1Hit := Array.mkEmpty thms.size
  for task in tasks do
    out := out ++ task.get
  return out

/-- Pure-Lean Union-Find find with path halving. -/
private def ufFind (parent : Array Nat) (x0 : Nat) : Nat × Array Nat := Id.run do
  let mut p := parent
  let mut x := x0
  while p[x]! != x do
    let gx := p[p[x]!]!
    p := p.set! x gx
    x := gx
  return (x, p)

/-- Striped worker helper for Stage-2 cross-module all-pairs cosine (`i % nt == tid`). -/
private def dedupWorker (thms : Array ThmRecord)
    (docVecs : Array (Array (String × Float)))
    (inv : Std.HashMap String (Array (Nat × Float)))
    (minTau : Float) (tid nt : Nat)
    : Array (Nat × Nat × Float) × Array (Nat × Float) := Id.run do
  let N := thms.size
  let mut acc : Array Float := Array.replicate N 0.0
  let mut edges : Array (Nat × Nat × Float) := #[]
  let mut localBest : Array Float := Array.replicate N 0.0
  let mut i := tid
  while i < N do
    let dv := docVecs[i]!
    if !dv.isEmpty then
      let modI := thms[i]!.mod
      let mut touched : Array Nat := #[]
      for (tok, wi) in dv do
        match inv.get? tok with
        | some postings =>
          for (j, wj) in postings do
            if j > i then
              let prev := acc[j]!
              if prev == 0.0 then
                touched := touched.push j
              acc := acc.set! j (prev + wi * wj)
        | none => pure ()
      for j in touched do
        let sim := acc[j]!
        acc := acc.set! j 0.0
        if thms[j]!.mod != modI then
          if sim > localBest[i]! then localBest := localBest.set! i sim
          if sim > localBest[j]! then localBest := localBest.set! j sim
          if sim >= minTau then
            edges := edges.push (i, j, sim)
    i := i + nt
  let mut bestUpdates : Array (Nat × Float) := #[]
  for k in [:N] do
    let v := localBest[k]!
    if v > 0.0 then bestUpdates := bestUpdates.push (k, v)
  return (edges, bestUpdates)

/-- Build Union-Find deduplication stats from an edge list at a given threshold `tau`. -/
def ufStatsAtTau (N : Nat) (edges : Array (Nat × Nat × Float)) (tau : Float)
    : Nat × Nat × Nat × Array Bool × Array Nat := Id.run do
  let mut isCloned : Array Bool := Array.replicate N false
  let mut parent : Array Nat := Array.ofFn (n := N) (fun i => i.val)
  for (i, j, sim) in edges do
    if sim >= tau then
      isCloned := isCloned.set! i true
      isCloned := isCloned.set! j true
      let (ri, p1) := ufFind parent i
      let (rj, p2) := ufFind p1 j
      parent := if ri != rj then
        if ri < rj then p2.set! rj ri else p2.set! ri rj
      else p2
  let mut nCloned : Nat := 0
  let mut roots : Std.HashSet Nat := {}
  let mut reps : Array Nat := Array.mkEmpty N
  for i in [:N] do
    if isCloned[i]! then nCloned := nCloned + 1
    let (r, p1) := ufFind parent i
    parent := p1
    roots := roots.insert r
    reps := reps.push r
  return (nCloned, roots.size, N - roots.size, isCloned, reps)

/--
Stage-2 cross-module near-clone deduplication & Union-Find clustering
(100% pure Lean 4, parallelized via striped `Task.spawn`, mathematically identical
to `libtiled_spgemm.so` + UF-95 across all thread counts).
Also optionally returns a multi-threshold sweep across `taus`.
-/
def dedupCrossModule (thms : Array ThmRecord) (tau : Float := 0.95)
    (fullConst : Bool := true) (nThreads : Nat := 1) (sweepTaus : Array Float := #[])
    : Stage2Result × Array (Float × Nat × Nat) := Id.run do
  let N := thms.size
  if N == 0 then
    return ({ tau, nTotal := 0, nCloned := 0, nClusters := 0, nRedundant := 0,
              isCloned := #[], bestCloneCos := #[], clusterRep := #[] }, #[])
  let mut toksPerDoc : Array (Array String) := Array.mkEmpty N
  let mut df : Std.HashMap String Nat := {}
  for t in thms do
    let tl := tokensFromConsts t.consts fullConst
    toksPerDoc := toksPerDoc.push tl
    for tok in tl do
      df := df.insert tok (df.getD tok 0 + 1)
  let nF := Float.ofNat N
  let mut idf : Std.HashMap String Float := {}
  for (tok, cnt) in df.toList do
    if cnt >= 1 then
      idf := idf.insert tok (Float.log ((nF + 1.0) / (Float.ofNat cnt + 1.0)) + 1.0)
  let mut docVecs : Array (Array (String × Float)) := Array.mkEmpty N
  let mut inv : Std.HashMap String (Array (Nat × Float)) := {}
  for i in [:N] do
    let tl := toksPerDoc[i]!
    let mut n2 : Float := 0.0
    let mut ws : Array (String × Float) := #[]
    for tok in tl do
      match idf.get? tok with
      | some w =>
        ws := ws.push (tok, w)
        n2 := n2 + w * w
      | none => pure ()
    if n2 > 0.0 then
      let invN := 1.0 / Float.sqrt n2
      let mut normWs : Array (String × Float) := Array.mkEmpty ws.size
      for (tok, w) in ws do
        let nv := w * invN
        normWs := normWs.push (tok, nv)
        inv := inv.insert tok ((inv.getD tok #[]).push (i, nv))
      docVecs := docVecs.push normWs
    else
      docVecs := docVecs.push #[]
  let mut minTau := tau
  for st in sweepTaus do
    if st < minTau then minTau := st
  let nt := max 1 (min nThreads N)
  let mut allEdges : Array (Nat × Nat × Float) := #[]
  let mut bestCos : Array Float := Array.replicate N 0.0
  if nt <= 1 then
    let (es, bu) := dedupWorker thms docVecs inv minTau 0 1
    allEdges := es
    for (k, v) in bu do
      if v > bestCos[k]! then bestCos := bestCos.set! k v
  else
    let mut tasks : Array (Task (Array (Nat × Nat × Float) × Array (Nat × Float))) := Array.mkEmpty nt
    for tid in [:nt] do
      let task := Task.spawn (prio := .dedicated) fun () =>
        dedupWorker thms docVecs inv minTau tid nt
      tasks := tasks.push task
    for task in tasks do
      let (es, bu) := task.get
      allEdges := allEdges ++ es
      for (k, v) in bu do
        if v > bestCos[k]! then bestCos := bestCos.set! k v
  let (nCloned, nClusters, nRedundant, isCloned, reps) := ufStatsAtTau N allEdges tau
  let mut sweepOut : Array (Float × Nat × Nat) := #[]
  for st in sweepTaus do
    let (nc, _, nr, _, _) := ufStatsAtTau N allEdges st
    sweepOut := sweepOut.push (st, nc, nr)
  return ({
    tau := tau
    nTotal := N
    nCloned := nCloned
    nClusters := nClusters
    nRedundant := nRedundant
    isCloned := isCloned
    bestCloneCos := bestCos
    clusterRep := reps
  }, sweepOut)

end LeanMine
