import Lean
import LeanMine.Types
import LeanMine.V2

namespace LeanMine

/-- Stage-4 lexicographic key matching `key_leanmine_full` in `exp3b_carleson_retro_benchmark.py`. -/
def cmpRanked (thms : Array ThmRecord) (verdicts : Std.HashMap String MetaMVerdict) (a b : Nat) : Bool :=
  let ta := thms[a]!
  let tb := thms[b]!
  let va := verdicts.getD ta.name {}
  let vb := verdicts.getD tb.name {}
  let subA := if va.isSubsumed then 0 else 1
  let subB := if vb.isSubsumed then 0 else 1
  if subA != subB then subA > subB
  else
    let glueA := if ta.isGlue then 0 else 1
    let glueB := if tb.isGlue then 0 else 1
    if glueA != glueB then glueA > glueB
    else
      let pureA := if ta.pureSig then 1 else 0
      let pureB := if tb.pureSig then 1 else 0
      if pureA != pureB then pureA > pureB
      else if ta.nSigInt != tb.nSigInt then ta.nSigInt < tb.nSigInt
      else
        let capA := min ta.nValInt 50
        let capB := min tb.nValInt 50
        if capA != capB then capA < capB
        else if ta.proofNodes != tb.proofNodes then ta.proofNodes > tb.proofNodes
        else ta.name > tb.name

def rankTheorems (thms : Array ThmRecord) (verdicts : Std.HashMap String MetaMVerdict) : Array Nat :=
  let idxs := Array.ofFn (n := thms.size) (fun i => i.val)
  idxs.qsort (cmpRanked thms verdicts)

private def isMathArea (s : String) : Bool :=
  s == "Algebra" || s == "AlgebraicGeometry" || s == "AlgebraicTopology" || s == "Analysis" ||
  s == "CategoryTheory" || s == "Combinatorics" || s == "Computability" || s == "Condensed" ||
  s == "Dynamics" || s == "FieldTheory" || s == "Geometry" || s == "GroupTheory" ||
  s == "InformationTheory" || s == "LinearAlgebra" || s == "MeasureTheory" || s == "ModelTheory" ||
  s == "NumberTheory" || s == "Probability" || s == "RepresentationTheory" || s == "RingTheory" ||
  s == "SetTheory" || s == "Topology"

def pct (num den : Nat) : String :=
  if den == 0 then "0.00%"
  else
    let x := (Float.ofNat num * 10000.0) / Float.ofNat den
    let xi := x.toUInt64.toNat
    s!"{xi / 100}.{if xi % 100 < 10 then "0" else ""}{xi % 100}%"

def fmtFloat3 (x : Float) : String :=
  let xi := (x * 1000.0 + 0.5).toUInt64.toNat
  let frac := xi % 1000
  let pad := if frac < 10 then "00" else if frac < 100 then "0" else ""
  s!"{xi / 1000}.{pad}{frac}"

def writeAuditJson
    (outPath : System.FilePath)
    (thms : Array ThmRecord)
    (stage1 : Array Stage1Hit)
    (stage2 : Stage2Result)
    (verdicts : Std.HashMap String MetaMVerdict)
    (ranked : Array Nat)
    (v2z : Array (Array Float) := #[]) (v2sc : Array Float := #[]) (rankedV2 : Array Nat := #[])
    (rankedV3 : Array Nat := #[]) (v4 : Array (String × Array Float × Array Nat) := #[]) : IO Unit := do
  let h ← IO.FS.Handle.mk outPath .write
  let mut posV2 : Array Nat := Array.replicate thms.size 0
  for r in [:rankedV2.size] do
    posV2 := posV2.set! rankedV2[r]! (r + 1)
  let mut posV3 : Array Nat := Array.replicate thms.size 0
  for r in [:rankedV3.size] do
    posV3 := posV3.set! rankedV3[r]! (r + 1)
  let fmtF (x : Float) : String := if x < 0.0 then "-" ++ fmtFloat3 (-x) else fmtFloat3 x
  -- v4: exact scores (`<mantissa>p<exponent>`, as `exactFloatStr`) and 1-based ranks per model
  let exactF (x : Float) : String :=
    if x == 0.0 then "0p0" else
      let (m, e) := x.frExp
      let neg := m < 0.0
      let mi := (Float.scaleB (if neg then -m else m) 53).toUInt64
      s!"{if neg then "-" else ""}{mi}p{e - 53}"
  let posV4 : Array (Array Nat) := v4.map fun (_, _, rk) => Id.run do
    let mut pos : Array Nat := Array.replicate thms.size 0
    for r in [:rk.size] do
      pos := pos.set! rk[r]! (r + 1)
    return pos
  let mut nPure : Nat := 0
  let mut nGlue : Nat := 0
  let mut nMetaMChecked : Nat := 0
  let mut nExact : Nat := 0
  let mut nCovers : Nat := 0
  let mut nGen : Nat := 0
  let mut nAnyCert : Nat := 0
  let mut nHasProp : Nat := 0
  let mut nUnusedProp : Nat := 0
  let mut nNonStdAx : Nat := 0
  for t in thms do
    if t.pureSig then nPure := nPure + 1
    if t.isGlue then nGlue := nGlue + 1
    match verdicts.get? t.name with
    | some v =>
      nMetaMChecked := nMetaMChecked + 1
      let hasE := !v.exactHits.isEmpty
      let hasC := !v.coverHits.isEmpty
      let hasG := !v.genHits.isEmpty
      if hasE then nExact := nExact + 1
      if hasC then nCovers := nCovers + 1
      if hasG then nGen := nGen + 1
      if hasE || hasC || hasG then nAnyCert := nAnyCert + 1
      if v.totPropHyps > 0 then nHasProp := nHasProp + 1
      if v.unusedPropHyps > 0 then nUnusedProp := nUnusedProp + 1
      if v.hasNonStdAxiom then nNonStdAx := nNonStdAx + 1
    | none => pure ()
  h.putStrLn "{"
  h.putStrLn s!"  \"n_theorems\": {thms.size},"
  h.putStrLn s!"  \"n_pure_sig\": {nPure},"
  h.putStrLn s!"  \"n_numeric_glue\": {nGlue},"
  h.putStrLn "  \"stage2_dedup\": {"
  h.putStrLn s!"    \"tau\": {fmtFloat3 stage2.tau},"
  h.putStrLn s!"    \"n_cloned\": {stage2.nCloned},"
  h.putStrLn s!"    \"n_clusters\": {stage2.nClusters},"
  h.putStrLn s!"    \"n_redundant\": {stage2.nRedundant}"
  h.putStrLn "  },"
  h.putStrLn "  \"stage3_metam\": {"
  h.putStrLn s!"    \"checked\": {nMetaMChecked},"
  h.putStrLn s!"    \"any_certified\": {nAnyCert},"
  h.putStrLn s!"    \"exact\": {nExact},"
  h.putStrLn s!"    \"covers\": {nCovers},"
  h.putStrLn s!"    \"generalizes\": {nGen},"
  h.putStrLn s!"    \"hyp_bearing\": {nHasProp},"
  h.putStrLn s!"    \"unused_prop_hyps\": {nUnusedProp},"
  h.putStrLn s!"    \"non_standard_axioms\": {nNonStdAx}"
  h.putStrLn "  },"
  h.putStrLn "  \"ranked_theorems\": ["
  for r in [:ranked.size] do
    let idx := ranked[r]!
    let t := thms[idx]!
    let s1 := if idx < stage1.size then stage1[idx]! else { bestConclCos := 0.0, bestRawCos := 0.0, topTargets := #[] }
    let v := verdicts.getD t.name {}
    let comma := if r + 1 < ranked.size then "," else ""
    let cl := if idx < stage2.isCloned.size then stage2.isCloned[idx]! else false
    let bcl := if idx < stage2.bestCloneCos.size then stage2.bestCloneCos[idx]! else 0.0
    h.putStrLn ("    {\"rank\":" ++ toString (r + 1) ++
      ",\"name\":\"" ++ escJson t.name ++
      "\",\"mod\":\"" ++ escJson t.mod ++
      "\",\"concl\":\"" ++ escJson t.concl ++
      "\",\"pure_sig\":" ++ (if t.pureSig then "true" else "false") ++
      ",\"n_sig_int\":" ++ toString t.nSigInt ++
      ",\"n_val_int\":" ++ toString t.nValInt ++
      ",\"proof_nodes\":" ++ toString t.proofNodes ++
      ",\"in_deg\":" ++ toString t.inDeg ++
      ",\"is_glue\":" ++ (if t.isGlue then "true" else "false") ++
      ",\"is_cloned\":" ++ (if cl then "true" else "false") ++
      ",\"best_clone_cos\":" ++ fmtFloat3 bcl ++
      ",\"best_mathlib_co\":" ++ fmtFloat3 s1.bestConclCos ++
      ",\"best_mathlib_cos\":" ++ fmtFloat3 s1.bestRawCos ++
      ",\"top_targets\":" ++ strArrJson s1.topTargets ++
      ",\"metam_exact\":" ++ strArrJson v.exactHits ++
      ",\"metam_covers\":" ++ strArrJson v.coverHits ++
      ",\"metam_gen\":" ++ strArrJson v.genHits ++
      ",\"unused_prop_hyps\":" ++ toString v.unusedPropHyps ++
      ",\"tot_prop_hyps\":" ++ toString v.totPropHyps ++
      ",\"non_std_axioms\":" ++ strArrJson v.nonStdAxioms ++
      ",\"metam_timeouts\":" ++ toString v.timeouts ++
      ",\"metam_missing_targets\":" ++ toString v.missingTargets ++
      ",\"metam_pool\":" ++ toString v.poolSize ++
      ",\"metam_errors\":" ++ toString v.errors ++
      ",\"replay\":" ++ strArrJson v.replay ++
      ",\"standalone\":" ++ (if t.standalone then "true" else "false") ++
      ",\"n_sig_np\":" ++ toString t.nSigNP ++
      ",\"n_val_np\":" ++ toString t.nValNP ++
      ",\"n_inst\":" ++ toString t.nInst ++
      ",\"name_sibling\":" ++ (if t.nameSibling then "true" else "false") ++
      ",\"v2_z\":[" ++ ",".intercalate ((v2z.getD idx #[]).toList.map fmtF) ++ "]" ++
      ",\"v2_score\":" ++ fmtF (v2sc.getD idx 0.0) ++
      ",\"rank_v2\":" ++ toString (posV2.getD idx 0) ++
      ",\"rank_v3\":" ++ toString (posV3.getD idx 0) ++
      String.join ((List.range v4.size).map fun k =>
        let (nm, sc, _) := v4[k]!
        ",\"" ++ nm ++ "_score\":\"" ++ exactF (sc.getD idx 0.0) ++ "\",\"rank_" ++ nm ++ "\":" ++
          toString ((posV4.getD k #[]).getD idx 0)) ++
      ",\"upstream_folder\":" ++ (if isUpstreamFolderModule t.mod then "true" else "false") ++
      ",\"relations\":" ++ strArrJson v.relations ++
      ",\"v2_cover\":" ++ strArrJson v.v2Cover ++
      ",\"missing_inst\":" ++ strArrJson v.missingInst ++
      ",\"canon_equal\":" ++ strArrJson v.canonEqual ++ "}" ++ comma)
  h.putStrLn "  ]"
  h.putStrLn "}"
  h.flush

end LeanMine
