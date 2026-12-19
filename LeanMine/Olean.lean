import Lean
import LeanMine.Types

open Lean

namespace LeanMine

/-- Strip Lean 4 compiler-generated helper / equational / congruence theorems. -/
def isAutoEqName (s : String) : Bool :=
  s == "eq_def" || s == "eq_unfold" ||
  (s.startsWith "eq_" && s.length > 3 && (s.drop 3).all Char.isDigit)

def isCongrName (s : String) : Bool :=
  s == "congr_simp" || (s.startsWith "hcongr_" && s.length > 7) ||
  (s.startsWith "congr_" && s.length > 6 && (s.drop 6).all Char.isDigit)

def isBoilerplate (n : Name) : Bool :=
  if n.isInternal then true
  else
    let full := n.toString
    if full.startsWith "_private." || (full.splitOn "._").length > 1 then true
    else
      match n with
      | .str _ s =>
        s == "rec" || s == "recOn" || s == "casesOn" || s == "noConfusion" ||
        s == "noConfusionType" || s == "below" || s == "ibelow" || s == "brecOn" ||
        s == "binductionOn" || s == "mk" || s == "inj" || s == "injEq" ||
        s == "sizeOf_spec" || s == "toFun" || s == "invFun" || s == "ctorIdx" ||
        s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_" ||
        isAutoEqName s || isCongrName s
      | _ => false

/-- Extract conclusion head constant name and binder arity from a theorem type `Expr`. -/
def analyzeSig (e : Expr) : String × Nat :=
  let rec go (e : Expr) (arity : Nat) : String × Nat :=
    match e with
    | .forallE _ _ body _ => go body (arity + 1)
    | .letE _ _ _ body _  => go body arity
    | .mdata _ body       => go body arity
    | _ =>
      match e.getAppFn with
      | .const n _ => (n.toString, arity)
      | _          => ("", arity)
  go e 0

/-- v2: number of instance-implicit binders in the leading `∀` telescope of a statement. -/
def countInstBinders (e : Expr) : Nat := Id.run do
  let mut t := e
  let mut n := 0
  let mut fuel := 512
  while fuel > 0 do
    fuel := fuel - 1
    match t with
    | .forallE _ _ b bi =>
      if bi.isInstImplicit then n := n + 1
      t := b
    | .mdata _ b => t := b
    | _ => fuel := 0
  return n

/-- v4: concrete number types counted by `countConcreteBinders`. -/
def concreteNumberTypes : List String :=
  ["Nat", "Int", "Rat", "Real", "Complex", "NNReal", "ENNReal"]

/-- v4: statement binders (outer `∀` telescope) whose type is a concrete number type. -/
def countConcreteBinders (e : Expr) : Nat := Id.run do
  let mut t := e
  let mut n := 0
  let mut fuel := 512
  while fuel > 0 do
    fuel := fuel - 1
    match t with
    | .forallE _ d b _ =>
      match d with
      | .const c _ => if concreteNumberTypes.contains c.toString then n := n + 1
      | _ => pure ()
      t := b
    | .mdata _ b => t := b
    | _ => fuel := 0
  return n

/-- v4: instance-implicit binders whose class is applied directly to a bound variable. -/
def countInstTVarBinders (e : Expr) : Nat := Id.run do
  let mut t := e
  let mut n := 0
  let mut fuel := 512
  while fuel > 0 do
    fuel := fuel - 1
    match t with
    | .forallE _ d b bi =>
      if bi.isInstImplicit && d.getAppArgs.any (fun a => a.isBVar) then n := n + 1
      t := b
    | .mdata _ b => t := b
    | _ => fuel := 0
  return n

/-- Exact elaborated proof-DAG node counter (matching `extract_mathlib_stream.lean`). -/
partial def countExprDag (e : Expr) (maxNodes : Nat := 20000) : Nat := Id.run do
  let mut visited : Std.HashSet Expr := {}
  let mut stack : Array Expr := #[e]
  while !stack.isEmpty && visited.size < maxNodes do
    let cur := stack.back!
    stack := stack.pop
    if !visited.contains cur then
      visited := visited.insert cur
      match cur with
      | .app f a        => stack := stack.push f |>.push a
      | .lam _ d b _    => stack := stack.push d |>.push b
      | .forallE _ d b _ => stack := stack.push d |>.push b
      | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
      | .mdata _ b      => stack := stack.push b
      | .proj _ _ b     => stack := stack.push b
      | _               => pure ()
  return visited.size

/--
Stage-4 Expr-exact numeric-glue detector directly on a theorem's kernel type `Expr`
(zero regex, zero source file parsing): detects concrete inequalities/conjunctions
dominated by hardcoded magic numeric literals (>= 3) or scientific/decimal literals.
-/
def isNumericGlueExpr (ty : Expr) (concl : String) : Bool := Id.run do
  let isIneq := concl == "LE.le" || concl == "LT.lt" || concl == "And" ||
                concl == "GE.ge" || concl == "GT.gt"
  if !isIneq then return false
  let mut nNonTriv : Nat := 0
  let mut nLarge   : Nat := 0
  let mut maxNum   : Nat := 0
  let mut hasSci   : Bool := false
  let mut visited  : Std.HashSet Expr := {}
  let mut stack    : Array Expr := #[ty]
  let mut steps    : Nat := 0
  while !stack.isEmpty && steps < 8000 do
    steps := steps + 1
    let cur := stack.back!
    stack := stack.pop
    if visited.contains cur then continue
    visited := visited.insert cur
    match cur with
    | .lit (.natVal n) =>
      if n >= 3 then
        nNonTriv := nNonTriv + 1
        if n >= 10 then nLarge := nLarge + 1
        if n > maxNum then maxNum := n
    | .const nm _ =>
      if nm.toString == "OfScientific.ofScientific" then
        hasSci := true
    | .app f a =>
      stack := stack.push f |>.push a
    | .lam _ d b _ =>
      stack := stack.push d |>.push b
    | .forallE _ d b _ =>
      stack := stack.push d |>.push b
    | .letE _ t v b _ =>
      stack := stack.push t |>.push v |>.push b
    | .mdata _ b =>
      stack := stack.push b
    | .proj _ _ b =>
      stack := stack.push b
    | _ => pure ()
  return hasSci || nNonTriv >= 4 || (nLarge >= 2 && maxNum >= 50) || maxNum >= 1000

/-- Recursively discover all primary `.olean` files under `rootDir` (sorted for determinism). -/
def discoverOleans (rootDir : System.FilePath) : IO (Array (String × System.FilePath)) := do
  let allFiles ← rootDir.walkDir
  let rootStr := rootDir.toString
  let rootNorm := if rootStr.endsWith "/" then rootStr else rootStr ++ "/"
  let mut out : Array (String × System.FilePath) := #[]
  for fp in allFiles do
    let s := fp.toString
    if s.endsWith ".olean" then
      let rel := if s.startsWith rootNorm then (s.drop rootNorm.length).toString else s
      let noExt := (rel.dropEnd 6).toString
      let modName := noExt.replace "/" "."
      out := out.push (modName, fp)
  return out.qsort (fun a b => a.1 < b.1)

/-- Stream a slice of project `.olean` files (worker helper for parallel Stage 0). -/
private unsafe def streamProjectChunkUnsafe (files : Array (String × System.FilePath))
    : IO (Array ThmRecord × Std.HashSet String × ProjModuleInfo) := do
  let mut thms : Array ThmRecord := #[]
  let mut projDefs : Std.HashSet String := {}
  let mut seenThm : Std.HashSet String := {}
  let mut mImports : Std.HashMap String (Array String) := {}
  let mut mConstMod : Std.HashMap String String := {}
  for (modName, fp) in files do
    let oleanPath := fp.toString
    let mut fnames : Array System.FilePath := #[fp]
    let srvPath : System.FilePath := oleanPath ++ ".server"
    let prvPath : System.FilePath := oleanPath ++ ".private"
    if ← srvPath.pathExists then fnames := fnames.push srvPath
    if ← prvPath.pathExists then fnames := fnames.push prvPath
    try
      let parts ← Lean.readModuleDataParts fnames
      for (modData, _) in parts.reverse do
        if !mImports.contains modName then
          mImports := mImports.insert modName (modData.imports.map (·.module.toString))
        let sz := modData.constNames.size
        for i in [:sz] do
          let n := modData.constNames[i]!
          let cinfo := modData.constants[i]!
          let nStr := n.toString
          projDefs := projDefs.insert nStr
          mConstMod := mConstMod.insert nStr modName
          if !isBoilerplate n && !seenThm.contains nStr then
            match cinfo with
            | .thmInfo _ =>
              seenThm := seenThm.insert nStr
              let (ch, arity) := analyzeSig cinfo.type
              let typeConsts := cinfo.type.getUsedConstants.map (·.toString)
              let valOpt := cinfo.value? (allowOpaque := true)
              let valConsts := match valOpt with
                | some v => v.getUsedConstants.map (·.toString)
                | none   => #[]
              let proofNodes := match valOpt with
                | some v => countExprDag v 20000
                | none   => 0
              let sigNodes := countExprDag cinfo.type 5000
              let isGlue := isNumericGlueExpr cinfo.type ch
              thms := thms.push {
                name := nStr
                mod := modName
                concl := ch
                consts := typeConsts
                valDeps := valConsts
                proofNodes := proofNodes
                sigNodes := sigNodes
                arity := arity
                isGlue := isGlue
                nInst := countInstBinders cinfo.type
                nULevels := cinfo.levelParams.length
                nConcrete := countConcreteBinders cinfo.type
                nInstTVar := countInstTVarBinders cinfo.type
              }
            | _ => pure ()
    catch e =>
      IO.eprintln s!"[LeanMine] WARN skipping {oleanPath}: {e}"
  return (thms, projDefs, { imports := mImports, constMod := mConstMod })

/-- Stream all project `.olean` modules directly in constant RAM (Stage 0, parallelized via `IO.asTask`). -/
unsafe def streamProjectOleansUnsafe (rootDir : System.FilePath) (nThreads : Nat := 1)
    : IO (Array ThmRecord × Std.HashSet String × Nat × ProjModuleInfo) := do
  let files ← discoverOleans rootDir
  let nt := max 1 (min nThreads (max 1 files.size))
  if nt <= 1 then
    let (thms, projDefs, minfo) ← streamProjectChunkUnsafe files
    return (thms, projDefs, files.size, minfo)
  let chunkSz := (files.size + nt - 1) / nt
  let mut tasks : Array (Task (Except IO.Error (Array ThmRecord × Std.HashSet String × ProjModuleInfo))) := #[]
  for tid in [:nt] do
    let lo := tid * chunkSz
    let hi := min files.size (lo + chunkSz)
    if lo < hi then
      let sub := files.extract lo hi
      let t ← IO.asTask (prio := .dedicated) (streamProjectChunkUnsafe sub)
      tasks := tasks.push t
  let mut allThms : Array ThmRecord := #[]
  let mut allDefs : Std.HashSet String := {}
  let mut seenThm : Std.HashSet String := {}
  let mut mImports : Std.HashMap String (Array String) := {}
  let mut mConstMod : Std.HashMap String String := {}
  for t in tasks do
    match t.get with
    | .ok (ts, ds, mi) =>
      for d in ds.toList do allDefs := allDefs.insert d
      for (k, v) in mi.imports.toList do mImports := mImports.insert k v
      for (k, v) in mi.constMod.toList do mConstMod := mConstMod.insert k v
      for r in ts do
        if !seenThm.contains r.name then
          seenThm := seenThm.insert r.name
          allThms := allThms.push r
    | .error e => throw e
  return (allThms, allDefs, files.size, { imports := mImports, constMod := mConstMod })

@[implemented_by streamProjectOleansUnsafe]
opaque streamProjectOleans (rootDir : System.FilePath) (nThreads : Nat := 1)
    : IO (Array ThmRecord × Std.HashSet String × Nat × ProjModuleInfo)

private unsafe def streamMathlibChunkUnsafe (files : Array (String × System.FilePath))
    : IO (Array TargetRecord × Std.HashSet String) := do
  let mut targets : Array TargetRecord := #[]
  let mut allNames : Std.HashSet String := {}
  let mut seenThm : Std.HashSet String := {}
  for (modName, fp) in files do
    let oleanPath := fp.toString
    let mut fnames : Array System.FilePath := #[fp]
    let srvPath : System.FilePath := oleanPath ++ ".server"
    let prvPath : System.FilePath := oleanPath ++ ".private"
    if ← srvPath.pathExists then fnames := fnames.push srvPath
    if ← prvPath.pathExists then fnames := fnames.push prvPath
    try
      let parts ← Lean.readModuleDataParts fnames
      for (modData, _) in parts.reverse do
        let sz := modData.constNames.size
        for i in [:sz] do
          let n := modData.constNames[i]!
          let cinfo := modData.constants[i]!
          let nStr := n.toString
          allNames := allNames.insert nStr
          if !isBoilerplate n && !seenThm.contains nStr then
            match cinfo with
            | .thmInfo _ =>
              seenThm := seenThm.insert nStr
              let (ch, _) := analyzeSig cinfo.type
              let typeConsts := cinfo.type.getUsedConstants.map (·.toString)
              targets := targets.push { name := nStr, mod := modName, concl := ch, consts := typeConsts }
            | _ => pure ()
    catch _ => pure ()
  return (targets, allNames)

/-- Stream a target Mathlib `.olean` directory into lightweight `TargetRecord`s (parallelized via `IO.asTask`). -/
unsafe def streamMathlibOleansUnsafe (rootDir : System.FilePath) (nThreads : Nat := 1)
    : IO (Array TargetRecord × Std.HashSet String × Nat) := do
  let files ← discoverOleans rootDir
  let nt := max 1 (min nThreads (max 1 files.size))
  if nt <= 1 then
    let (targets, allNames) ← streamMathlibChunkUnsafe files
    return (targets, allNames, files.size)
  let chunkSz := (files.size + nt - 1) / nt
  let mut tasks : Array (Task (Except IO.Error (Array TargetRecord × Std.HashSet String))) := #[]
  for tid in [:nt] do
    let lo := tid * chunkSz
    let hi := min files.size (lo + chunkSz)
    if lo < hi then
      let sub := files.extract lo hi
      let t ← IO.asTask (prio := .dedicated) (streamMathlibChunkUnsafe sub)
      tasks := tasks.push t
  let mut allTargets : Array TargetRecord := #[]
  let mut allNames : Std.HashSet String := {}
  let mut seenThm : Std.HashSet String := {}
  for t in tasks do
    match t.get with
    | .ok (ts, ns) =>
      for nm in ns.toList do allNames := allNames.insert nm
      for r in ts do
        if !seenThm.contains r.name then
          seenThm := seenThm.insert r.name
          allTargets := allTargets.push r
    | .error e => throw e
  return (allTargets, allNames, files.size)

@[implemented_by streamMathlibOleansUnsafe]
opaque streamMathlibOleans (rootDir : System.FilePath) (nThreads : Nat := 1)
    : IO (Array TargetRecord × Std.HashSet String × Nat)

/-- Enrich extracted `ThmRecord`s with Stage-0 provenance (`pureSig`, `nSigInt`, `nValInt`) & call graph (`inDeg`, `outDeg`). -/
def enrichProvenanceAndGraph (thms : Array ThmRecord) (projDefs : Std.HashSet String)
    : Array ThmRecord := Id.run do
  let mut projAll := projDefs
  for t in thms do
    projAll := projAll.insert t.name
  let mut inDeg : Std.HashMap String Nat := {}
  let mut outDeg : Array Nat := Array.mkEmpty thms.size
  for t in thms do
    let mut seen : Std.HashSet String := {}
    let mut od : Nat := 0
    for c in t.valDeps do
      if c != t.name && projAll.contains c && !seen.contains c then
        seen := seen.insert c
        od := od + 1
        let prev := inDeg.getD c 0
        inDeg := inDeg.insert c (prev + 1)
    outDeg := outDeg.push od
  let mut out : Array ThmRecord := Array.mkEmpty thms.size
  for i in [:thms.size] do
    let t := thms[i]!
    let mut seenS : Std.HashSet String := {}
    let mut nSig : Nat := 0
    for c in t.consts do
      if projAll.contains c && !seenS.contains c then
        seenS := seenS.insert c
        nSig := nSig + 1
    let nVal := outDeg[i]!
    out := out.push { t with
      nSigInt := nSig
      nValInt := nVal
      pureSig := (nSig == 0)
      inDeg   := inDeg.getD t.name 0
      outDeg  := nVal
    }
  return out

/-- Optional JSONL loader for cross-toolchain equivalence verification (e.g. historical Carleson v4.22). -/
def loadProjectJsonl (jsonlPath : System.FilePath) (defsPath : String)
    : IO (Array ThmRecord × Std.HashSet String) := do
  let mut projDefs : Std.HashSet String := {}
  if !defsPath.isEmpty then
    let dlines ← IO.FS.lines defsPath
    for ln in dlines do
      let s := ln.trimAscii.toString
      if !s.isEmpty then projDefs := projDefs.insert s
  let lines ← IO.FS.lines jsonlPath
  let mut thms : Array ThmRecord := #[]
  for ln in lines do
    let s := ln.trimAscii.toString
    if s.isEmpty then continue
    match Json.parse s with
    | .error _ => pure ()
    | .ok j =>
      let nm := (j.getObjValAs? String "name").toOption.getD ""
      if nm.isEmpty then continue
      if nm.startsWith "_private." || nm.startsWith "Lean." || nm.startsWith "Init." ||
         nm.startsWith "Std." || (nm.splitOn "._").length > 1 ||
         nm.endsWith ".eq_1" || nm.endsWith ".eq_2" || nm.endsWith ".eq_3" ||
         nm.endsWith ".congr_simp" then
        continue
      let mod := (j.getObjValAs? String "mod").toOption.getD ""
      let concl := (j.getObjValAs? String "concl").toOption.getD ""
      let consts := (j.getObjValAs? (Array String) "consts").toOption.getD #[]
      let valDeps := (j.getObjValAs? (Array String) "val_deps").toOption.getD
        ((j.getObjValAs? (Array String) "vdeps").toOption.getD #[])
      let pn := (j.getObjValAs? Nat "proof_dag_nodes").toOption.getD
        ((j.getObjValAs? Nat "pn").toOption.getD 0)
      let sn := (j.getObjValAs? Nat "sig_nodes").toOption.getD 0
      let ar := (j.getObjValAs? Nat "arity").toOption.getD 0
      thms := thms.push {
        name := nm, mod := mod, concl := concl,
        consts := consts, valDeps := valDeps,
        proofNodes := pn, sigNodes := sn, arity := ar
      }
  return (thms, projDefs)

/-- Optional JSONL loader for Mathlib target shards (comma-separated paths). -/
def loadMathlibJsonls (pathsCsv : String) : IO (Array TargetRecord × Std.HashSet String) := do
  let mut targets : Array TargetRecord := #[]
  let mut allNames : Std.HashSet String := {}
  for p in pathsCsv.splitOn "," do
    let path := p.trimAscii.toString
    if path.isEmpty then continue
    let lines ← IO.FS.lines path
    for ln in lines do
      let s := ln.trimAscii.toString
      if s.isEmpty then continue
      match Json.parse s with
      | .error _ => pure ()
      | .ok j =>
        let nm := (j.getObjValAs? String "name").toOption.getD ""
        if nm.isEmpty then continue
        let concl := (j.getObjValAs? String "concl").toOption.getD ""
        let consts := (j.getObjValAs? (Array String) "consts").toOption.getD #[]
        allNames := allNames.insert nm
        targets := targets.push { name := nm, concl := concl, consts := consts }
  return (targets, allNames)

end LeanMine
