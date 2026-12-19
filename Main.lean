import LeanMine

open LeanMine

private def parseFloatOpt (s : String) (dflt : Float) : Float :=
  match s.splitOn "." with
  | [a] => match a.toNat? with | some n => Float.ofNat n | none => dflt
  | [a, b] =>
    match a.toNat?, b.toNat? with
    | some na, some nb =>
      let denom := Float.ofNat (10 ^ b.length)
      Float.ofNat na + Float.ofNat nb / denom
    | _, _ => dflt
  | _ => dflt

private def parseSignedFloat (s : String) : Float :=
  let t := s.trimAscii.toString
  let rest := String.mk (t.toList.drop 1)
  if t.startsWith "-" then -(parseFloatOpt rest 0.0)
  else parseFloatOpt (if t.startsWith "+" then rest else t) 0.0

private def readPeakRssKiB : IO Nat := do
  try
    let lines ← IO.FS.lines "/proc/self/status"
    for ln in lines do
      if ln.startsWith "VmHWM:" then
        let parts := ln.splitOn " " |>.filter (fun s => !s.isEmpty)
        for p in parts do
          match p.trimAscii.toString.toNat? with
          | some n => return n
          | none   => pure ()
    return 0
  catch _ => return 0

private def parseArgs (args : List String) : Config :=
  let rec go (xs : List String) (cfg : Config) : Config :=
    match xs with
    | [] => cfg
    | "--proj-olean" :: v :: rest    => go rest { cfg with projOleanDir := v }
    | "--mathlib-olean" :: v :: rest => go rest { cfg with mathlibOleanDir := v }
    | "--proj-jsonl" :: v :: rest    => go rest { cfg with projJsonl := v }
    | "--proj-defs" :: v :: rest     => go rest { cfg with projDefsTxt := v }
    | "--mathlib-jsonl" :: v :: rest => go rest { cfg with mathlibJsonl := v }
    | "--search-path" :: v :: rest   => go rest { cfg with searchPath := v }
    | "--out" :: v :: rest           => go rest { cfg with outJson := v }
    | "--tau" :: v :: rest           => go rest { cfg with tau := parseFloatOpt v 0.95 }
    | "--topk" :: v :: rest          => go rest { cfg with topk := v.toNat?.getD 12 }
    | "--max-df-pct" :: v :: rest    => go rest { cfg with maxDfPct := v.toNat?.getD 15 }
    | "--top" :: v :: rest           => go rest { cfg with topPrint := v.toNat?.getD 25 }
    | "--threads" :: v :: rest       => go rest { cfg with threads := max 1 (v.toNat?.getD 1) }
    | "--tau-sweep" :: rest          => go rest { cfg with tauSweep := true }
    | "--skip-stage2" :: rest        => go rest { cfg with skipStage2 := true }
    | "--metam" :: rest              => go rest { cfg with runMetaM := true }
    | "--metam-all" :: rest          => go rest { cfg with runMetaM := true, pureOnlyMetaM := false }
    | "--leaf-self" :: rest          => go rest { cfg with fullConstSelf := false }
    | "--v2-weights" :: v :: rest    => go rest { cfg with v2WeightsCsv := v }
    | "--v2-struct" :: rest          => go rest { cfg with v2Struct := true }
    | "--exact-top" :: v :: rest     => go rest { cfg with exactTop := v.toNat?.getD 0 }
    | "--v4-dump" :: v :: rest       => go rest { cfg with v4Dump := v }
    | "--v4-dump-mathlib" :: v :: rest => go rest { cfg with v4DumpMathlib := v }
    | "--v4-meta" :: v :: rest       => go rest { cfg with v4Meta := v }
    | "--v4" :: rest                 => go rest { cfg with v4 := true }
    | "--v4-s3" :: v :: rest         => go rest { cfg with v4S3 := v }
    | "--exact-hb" :: v :: rest      => go rest { cfg with exactHb := v.toNat?.getD 20000 }
    | _ :: rest                      => go rest cfg
  go args {}

def usage : String :=
  "LeanMine (100% Pure Lean 4 Kernel-Level Proof Mining CLI)\n" ++
  "Usage: lake exe leanmine [options]\n" ++
  "  --proj-olean <dir>       Project compiled .olean root directory (Stage 0)\n" ++
  "  --mathlib-olean <dir>    Pinned Mathlib .olean root directory (Stage 1)\n" ++
  "  --proj-jsonl <file>      Alternative: pre-extracted project .olean JSONL\n" ++
  "  --proj-defs <file>       Alternative: pre-extracted project defs list\n" ++
  "  --mathlib-jsonl <csv>    Alternative: comma-separated Mathlib JSONL shards\n" ++
  "  --search-path <paths>    Colon-separated LEAN_PATH entries for live MetaM\n" ++
  "  --threads <nat>          Parallel native Lean Task workers (default 1)\n" ++
  "  --tau-sweep              Evaluate exact clones & UF across tau in {0.80,0.85,0.90,0.92,0.95,0.98}\n" ++
  "  --skip-stage2            Skip Stage-2 self-dedup (for pure Stage-1 scaling benchmarks)\n" ++
  "  --metam                  Run Stage-3 live Lean MetaM + unused-hyp + axiom audit (pure-sig)\n" ++
  "  --metam-all              Run Stage-3 live MetaM across all extracted theorems\n" ++
  "  --tau <float>            Stage-2 cross-module near-clone threshold (default 0.95)\n" ++
  "  --topk <nat>             Stage-1 concl*consts top-k retrieval count (default 12)\n" ++
  "  --max-df-pct <nat>       ignore constants in more than this % of Mathlib theorems (default 15)\n" ++
  "  --top <nat>              Number of top ranked theorems to print (default 25)\n" ++
  "  --out <file.json>        Write full structured JSON audit report\n" ++
  "  --v2-weights <csv>       Override the frozen v2 weights (development only)\n" ++
  "  --v2-struct              Stage 3: relations, discrimination-tree targets, graded transparency\n" ++
  "  --exact-top <nat>        Stage 3b: library search on the top-n v2 candidates (Mathlib-only env)\n" ++
  "  --exact-hb <nat>         Stage 3b: heartbeat budget per search, thousands (default 20000)\n" ++
  "  --v4-dump <tsv>          v4: raw compiled-code features of every theorem (development)\n" ++
  "  --v4-dump-mathlib <tsv>  v4: Mathlib theorem names, modules and statement constants\n" ++
  "  --v4-meta <tsv>          v4: @[simp] and docstring flags of every theorem, then stop\n" ++
  "  --v4                     v4: learned scores and rankings (v4L; v4H too with --v4-s3) in the JSON\n" ++
  "  --v4-s3 <tsv>            v4H: S3 inputs per theorem (benchmarks/v4/history4.py)\n"

def main (args : List String) : IO UInt32 := do
  if args.isEmpty || args.contains "--help" || args.contains "-h" then
    IO.println usage
    return 0
  let cfg := parseArgs args
  let t0 ← IO.monoMsNow

  -- Stage 0: Load project theorems & definitions directly from compiled .olean files (or JSONL)
  let (rawThms, projDefs, nModFiles, minfo) ←
    if !cfg.projOleanDir.isEmpty then
      streamProjectOleans cfg.projOleanDir cfg.threads
    else if !cfg.projJsonl.isEmpty then
      let (ts, ds) ← loadProjectJsonl cfg.projJsonl cfg.projDefsTxt
      pure (ts, ds, 0, ({} : ProjModuleInfo))
    else
      IO.eprintln "Error: specify --proj-olean <dir> or --proj-jsonl <file>."
      return 1
  let thms := enrichPortability (enrichProvenanceAndGraph rawThms projDefs) minfo
  let nStandalone := minfo.imports.toList.foldl (fun acc (_, imps) =>
    if imps.any (fun i => minfo.imports.contains i) then acc else acc + 1) 0
  let nPure := thms.foldl (fun acc t => if t.pureSig then acc + 1 else acc) 0
  let nGlue := thms.foldl (fun acc t => if t.isGlue then acc + 1 else acc) 0
  let t1 ← IO.monoMsNow
  IO.println s!"[Stage 0] Extracted {thms.size} theorems ({nModFiles} .oleans, T={cfg.threads}) | pure-Mathlib-sig={nPure} ({pct nPure thms.size}) | numeric-glue={nGlue} | standalone modules={nStandalone}/{minfo.imports.size} [{t1 - t0} ms]"
  if !cfg.v4Meta.isEmpty then
    writeV4MetaDump cfg.v4Meta cfg.searchPath thms
    IO.println s!"[v4] wrote @[simp] and docstring flags of {thms.size} theorems -> {cfg.v4Meta}"
    return 0

  -- Stage 1: Mathlib concl*consts inverted index & retrieval
  let (mlTargets, mlNames, nMlFiles) ←
    if !cfg.mathlibOleanDir.isEmpty then
      streamMathlibOleans cfg.mathlibOleanDir cfg.threads
    else if !cfg.mathlibJsonl.isEmpty then
      let (ts, ns) ← loadMathlibJsonls cfg.mathlibJsonl
      pure (ts, ns, 0)
    else
      pure (#[], {}, 0)
  let t1b ← IO.monoMsNow
  let stage1 ←
    if mlTargets.isEmpty then
      pure (thms.map (fun _ => { bestConclCos := 0.0, bestRawCos := 0.0, topTargets := #[] }))
    else
      let idx := buildTargetIndex mlTargets true cfg.maxDfPct
      let t1c ← IO.monoMsNow
      let hits := queryBatchConclOuter idx thms cfg.topk true cfg.threads
      let t2 ← IO.monoMsNow
      IO.println s!"[Stage 1] Loaded {mlTargets.size} Mathlib thms ({nMlFiles} .oleans) [{t1b - t1} ms] | built index [{t1c - t1b} ms] | queried top-{cfg.topk} (T={cfg.threads}) [{t2 - t1c} ms]"
      pure hits

  -- v2: Mathlib name siblings (needs the Mathlib names of Stage 1)
  let thms := enrichNameSiblings thms mlNames
  let nSib := thms.foldl (fun acc t => if t.nameSibling then acc + 1 else acc) 0
  IO.println s!"[v2] Mathlib name siblings: {nSib}/{thms.size}"

  -- Stage 2: Cross-module near-clone detection & Union-Find clustering
  let t2s ← IO.monoMsNow
  let sweepTaus : Array Float := if cfg.tauSweep then #[0.80, 0.85, 0.90, 0.92, 0.95, 0.98] else #[]
  let (stage2, sweepRes) :=
    if cfg.skipStage2 then
      ({ tau := cfg.tau, nTotal := thms.size, nCloned := 0, nClusters := thms.size, nRedundant := 0,
         isCloned := #[], bestCloneCos := #[], clusterRep := #[] }, #[])
    else
      dedupCrossModule thms cfg.tau cfg.fullConstSelf cfg.threads sweepTaus
  let t2e ← IO.monoMsNow
  if !cfg.skipStage2 then
    IO.println s!"[Stage 2] Cross-module near-clones >= {fmtFloat3 cfg.tau} (T={cfg.threads}): {stage2.nCloned}/{stage2.nTotal} ({pct stage2.nCloned stage2.nTotal}) | UF redundant: {stage2.nRedundant} ({pct stage2.nRedundant stage2.nTotal}) [{t2e - t2s} ms]"
    for (st, nc, nr) in sweepRes do
      IO.println s!"  [TauSweep] tau={fmtFloat3 st} clones={nc} ({pct nc stage2.nTotal}) uf_redundant={nr} ({pct nr stage2.nTotal})"

  -- Stage 3: Live Lean MetaM subsumption + unused-Prop-hyps + axiom audit
  let (verdicts, pureTypes, v4Flags) ←
    if cfg.runMetaM then
      let t3s ← IO.monoMsNow
      let mut targetModMap : Std.HashMap String String := {}
      for mt in mlTargets do
        if !mt.mod.isEmpty then
          targetModMap := targetModMap.insert mt.name mt.mod
      let (vs, tys, fl) ← runStage3MetaM cfg.searchPath thms stage1 mlNames targetModMap cfg.pureOnlyMetaM cfg.v2Struct
      let t3e ← IO.monoMsNow
      let mut nEx := 0; let mut nCov := 0; let mut nGen := 0; let mut nAny := 0
      let mut nHP := 0; let mut nUP := 0; let mut nAx := 0
      for (_, v) in vs.toList do
        if !v.exactHits.isEmpty then nEx := nEx + 1
        if !v.coverHits.isEmpty then nCov := nCov + 1
        if !v.genHits.isEmpty then nGen := nGen + 1
        if !v.exactHits.isEmpty || !v.coverHits.isEmpty || !v.genHits.isEmpty then nAny := nAny + 1
        if v.totPropHyps > 0 then nHP := nHP + 1
        if v.unusedPropHyps > 0 then nUP := nUP + 1
        if v.hasNonStdAxiom then nAx := nAx + 1
      let mut nTo := 0; let mut nErr := 0; let mut nRepOk := 0; let mut nRepOut := 0
      let mut nRepKErr := 0; let mut nRepKTo := 0
      for (_, v) in vs.toList do
        nTo := nTo + v.timeouts
        nErr := nErr + v.errors
        for r in v.replay do
          if r.endsWith "|ok" || r.endsWith "|ok_full_env" then nRepOk := nRepOk + 1
          else if r.endsWith "|kernel_error" then nRepKErr := nRepKErr + 1
          else if r.endsWith "|kernel_timeout" then nRepKTo := nRepKTo + 1
          else nRepOut := nRepOut + 1
      IO.println s!"[Stage 3] Live MetaM ({vs.size} checked): {nAny} certified ({nEx} exact, {nCov} covers, {nGen} generalizes) | unused Prop hyps: {nUP}/{nHP} ({pct nUP nHP}) | non-std axioms: {nAx} [{t3e - t3s} ms]"
      let nMiss := vs.toList.foldl (fun acc (_, v) => acc + v.missingTargets) 0
      let nPool := vs.toList.foldl (fun acc (_, v) => acc + v.poolSize) 0
      IO.println s!"[Stage 3] pool targets: {nPool}, of which {nMiss} absent from the Stage-3 environment (not checked)"
      IO.println s!"[Stage 3] one-step checks: {nTo} timeouts, {nErr} other exceptions | witness replay: {nRepOk} ok, {nRepOut} not expressible in Mathlib alone, {nRepKErr} kernel errors, {nRepKTo} kernel timeouts"
      if cfg.v2Struct then
        let mut nRel := 0; let mut nV2c := 0; let mut nMiss := 0; let mut nCanon := 0
        let mut kinds : Std.HashMap String Nat := {}
        let mut hows : Std.HashMap String Nat := {}
        for (_, v) in vs.toList do
          if !v.relations.isEmpty then nRel := nRel + 1
          if v.v2Cover.any (fun s => (s.splitOn "|").getLast! == "ok") && !v.isSubsumed then nV2c := nV2c + 1
          if !v.missingInst.isEmpty then nMiss := nMiss + 1
          if !v.canonEqual.isEmpty then nCanon := nCanon + 1
          for r in v.relations do
            let k := (r.splitOn "|")[1]!
            kinds := kinds.insert k (kinds.getD k 0 + 1)
          for r in v.v2Cover do
            let k := (r.splitOn "|")[1]! ++ "/" ++ (r.splitOn "|").getLast!
            hows := hows.insert k (hows.getD k 0 + 1)
        IO.println s!"[Stage 3 v2] theorems with a relation: {nRel} {kinds.toList} | canonical-key equal: {nCanon} | newly covered: {nV2c} {hows.toList} | missing instance: {nMiss}"
      pure (vs, tys, fl)
    else
      pure ({}, {}, {})

  -- Stage 4: Rank by unsubsumed, non-glue, pure-sig, portability, ProofNodes
  let ranked := rankTheorems thms verdicts
  let weights : Array Float :=
    if cfg.v2WeightsCsv.isEmpty then v2DefaultWeights
    else (cfg.v2WeightsCsv.splitOn ",").toArray.map (fun w => parseSignedFloat w)
  let (v2z, v2sc) := v2Scores thms stage1 weights
  if !cfg.v4Dump.isEmpty then
    writeV4Dump cfg.v4Dump thms (v4Features thms mlTargets v2sc) v2sc v2z
    IO.println s!"[v4] wrote raw features of {thms.size} theorems -> {cfg.v4Dump}"
  if !cfg.v4DumpMathlib.isEmpty then
    writeV4MathlibDump cfg.v4DumpMathlib mlTargets
    IO.println s!"[v4] wrote {mlTargets.size} Mathlib theorems -> {cfg.v4DumpMathlib}"
  let mut verdicts := verdicts
  let mut rankedV2 := rankV2 thms verdicts v2sc
  -- Stage 3b: library search on the top v2 candidates whose statement is Mathlib-only
  if cfg.exactTop > 0 && !pureTypes.isEmpty then
    let t3b ← IO.monoMsNow
    let mut goals : Array (String × List Lean.Name × Lean.Expr) := #[]
    for idx in rankedV2 do
      if goals.size >= cfg.exactTop then break
      let t := thms[idx]!
      if (verdicts.getD t.name {}).isSubsumedV2 then continue
      match pureTypes.get? t.name with
      | some (lps, ty) => goals := goals.push (t.name, lps, ty)
      | none => pure ()
    let mut mods : Std.HashSet String := {}
    for (_, imps) in minfo.imports.toList do
      for i in imps do
        if mathlibSideRoots.contains ((i.splitOn ".").head!) then mods := mods.insert i
    let res ← runExactSearch cfg.searchPath mods.toArray goals cfg.exactHb
    let mut nOk := 0
    let mut stats : Std.HashMap String Nat := {}
    for (nm, st) in res.toList do
      stats := stats.insert st (stats.getD st 0 + 1)
      let v := verdicts.getD nm {}
      verdicts := verdicts.insert nm { v with v2Cover := v.v2Cover.push s!"*|exact?|{st}" }
      if st == "ok" then nOk := nOk + 1
    let t3e ← IO.monoMsNow
    IO.println s!"[Stage 3b] library search on {goals.size} candidates: {nOk} proved from Mathlib alone {stats.toList} [{t3e - t3b} ms]"
    rankedV2 := rankV2 thms verdicts v2sc
  let kV2 := min cfg.topPrint rankedV2.size
  IO.println s!"[v2] weights {weights} | top-{kV2}:"
  for r in [:kV2] do
    let t := thms[rankedV2[r]!]!
    IO.println s!"  #{r + 1} {t.name} | mod={t.mod} | standalone={t.standalone} nSigNP={t.nSigNP} nValNP={t.nValNP} sib={t.nameSibling} PN={t.proofNodes}"
  let kShow := min cfg.topPrint ranked.size
  IO.println s!"[Stage 4] Top-{kShow} Portable Pure-Mathlib Candidates:"
  for r in [:kShow] do
    let idx := ranked[r]!
    let t := thms[idx]!
    let co := if idx < stage1.size then stage1[idx]!.bestConclCos else 0.0
    IO.println s!"  #{r + 1} {t.name} | mod={t.mod} | pure={t.pureSig} intDeps={t.nValInt} PN={t.proofNodes} ml_co={fmtFloat3 co}"

  -- v4 (benchmarks/v4/PROTOCOL.md): the learned scores, v4L always, v4H when S3 inputs are given
  let mut v4 : Array (String × Array Float × Array Nat) := #[]
  if cfg.v4 then
    let (s3cols, s3) ← if cfg.v4S3.isEmpty then pure (#[], {}) else readV4S3 cfg.v4S3
    -- without Stage 3 (verification runs), the flags come from importing the project environment
    let v4Flags ← if !cfg.runMetaM && !cfg.searchPath.isEmpty then v4MetaFlags cfg.searchPath thms
      else pure v4Flags
    let G := v4Columns thms v2z (v4Features thms mlTargets v2sc) v4Flags s3cols s3
    let models := if cfg.v4S3.isEmpty then #[v4LModel] else #[v4LModel, v4HModel]
    for m in models do
      -- a variant that did not meet the adoption rule is v3: folder tier, then the v2 score
      let sc := if m.kind == "v3" then v2sc else v4Scores m G thms.size
      v4 := v4.push (m.name, sc, rankV4 thms verdicts sc m.soft)
    IO.println s!"[v4] scored {thms.size} theorems with {models.map (·.name)} (flags for {v4Flags.size}, S3 columns {s3cols.size})"
  if !cfg.outJson.isEmpty then
    writeAuditJson cfg.outJson thms stage1 stage2 verdicts ranked v2z v2sc rankedV2 (rankV3 thms verdicts v2sc) v4
    IO.println s!"[LeanMine] Wrote full JSON audit -> {cfg.outJson}"

  let tEnd ← IO.monoMsNow
  let rssKiB ← readPeakRssKiB
  IO.println s!"[LeanMine] Complete in {tEnd - t0} ms | peak_rss_kib={rssKiB} ({rssKiB / 1024} MiB)."
  return 0
