import Lean
import LeanMine.Types
import LeanMine.Relate

open Lean Meta

namespace LeanMine

def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc part => Name.str acc part) Name.anonymous

/-- Outcome of one one-step coverage check. -/
inductive CoverResult where
  | covered (witness : Expr)
  | notCovered
  | timeout
  | error
  deriving Inhabited

def CoverResult.isCovered : CoverResult → Bool
  | .covered _ => true
  | _ => false

/-- Heartbeat budget of one one-step check and of one kernel replay (in thousands, as the
`maxHeartbeats` option). -/
def stage3HeartbeatBudget : Nat := 25000

/-- Exact one-step `MetaM` subsumption check matching `verify_a4_metam.lean`: does `srcName`, with
its arguments instantiated by the target's binders (instances by synthesis), prove `targetType`?
Returns the witness term on success. Heartbeat timeouts and other exceptions are reported
separately instead of being counted as misses. -/
def checkOneStepCoversR (srcName : Name) (targetType : Expr) : MetaM CoverResult := do
  let env ← getEnv
  if !env.constants.contains srcName then return .notCovered
  let initHb ← IO.getNumHeartbeats
  let body : MetaM CoverResult :=
    withTheReader Core.Context
      (fun ctx => { ctx with initHeartbeats := initHb, maxHeartbeats := stage3HeartbeatBudget * 1000 }) do
    withTransparency .reducible do
    withNewMCtxDepth do
      forallTelescope targetType fun fvars tgtBody => do
        let srcExpr ← mkConstWithFreshMVarLevels srcName
        let srcType ← inferType srcExpr
        let (mvars, binderInfos, srcBody) ← forallMetaTelescope srcType
        let conclOk ← isDefEq srcBody tgtBody
        if !conclOk then return .notCovered
        let mut allSolved := true
        for i in [:mvars.size] do
          let mv := mvars[i]!
          if !(← mv.mvarId!.isAssigned) then
            let bi := binderInfos[i]!
            let mvType ← inferType mv
            if bi == .instImplicit then
              match (← trySynthInstance mvType) with
              | .some inst =>
                if !(← isDefEq mv inst) then allSolved := false
              | _ => allSolved := false
            else
              let mut matched := false
              for fv in fvars do
                let s ← saveState
                if (← isDefEq mv fv) then
                  matched := true
                  break
                else
                  restoreState s
              if !matched then allSolved := false
        if !allSolved then return .notCovered
        let appTerm ← instantiateMVars (mkAppN srcExpr mvars)
        if appTerm.hasMVar then return .notCovered
        let witness ← mkLambdaFVars fvars appTerm
        let witType ← inferType witness
        if ← isDefEq witType targetType then
          let w ← instantiateMVars witness
          if w.hasMVar then return .notCovered
          return .covered w
        else return .notCovered
  tryCatchRuntimeEx body fun ex =>
    if ex.isMaxHeartbeat then return .timeout else return .error

/-- Outcome of a v2 graded one-step check. -/
inductive GradedResult where
  | covered (witness : Expr)
  | missingInst (ty : Expr)
  | notCovered
  | timeout
  | error
  deriving Inhabited

/-- `checkOneStepCoversR` at a given transparency; when the conclusions unify and only instance
synthesis fails, reports the first instance type that cannot be found. -/
def checkGraded (srcName : Name) (targetType : Expr) (tr : TransparencyMode) : MetaM GradedResult := do
  let env ← getEnv
  if !env.constants.contains srcName then return .notCovered
  let initHb ← IO.getNumHeartbeats
  let body : MetaM GradedResult :=
    withTheReader Core.Context
      (fun ctx => { ctx with initHeartbeats := initHb, maxHeartbeats := stage3HeartbeatBudget * 1000 }) do
    withTransparency tr do
    withNewMCtxDepth do
      forallTelescope targetType fun fvars tgtBody => do
        let srcExpr ← mkConstWithFreshMVarLevels srcName
        let srcType ← inferType srcExpr
        let (mvars, binderInfos, srcBody) ← forallMetaTelescope srcType
        if !(← isDefEq srcBody tgtBody) then return .notCovered
        let mut missing : Option Expr := none
        let mut allSolved := true
        for i in [:mvars.size] do
          let mv := mvars[i]!
          if !(← mv.mvarId!.isAssigned) then
            let mvType ← instantiateMVars (← inferType mv)
            if binderInfos[i]! == .instImplicit then
              match (← trySynthInstance mvType) with
              | .some inst =>
                if !(← isDefEq mv inst) then allSolved := false
              | _ =>
                allSolved := false
                if missing.isNone && !mvType.hasMVar then missing := some mvType
            else
              let mut matched := false
              for fv in fvars do
                let st ← saveState
                if (← isDefEq mv fv) then
                  matched := true
                  break
                else
                  restoreState st
              if !matched then allSolved := false
        if !allSolved then
          return match missing with | some ty => .missingInst ty | none => .notCovered
        let appTerm ← instantiateMVars (mkAppN srcExpr mvars)
        if appTerm.hasMVar then return .notCovered
        let witness ← mkLambdaFVars fvars appTerm
        if ← isDefEq (← inferType witness) targetType then
          let w ← instantiateMVars witness
          if w.hasMVar then return .notCovered
          return .covered w
        else return .notCovered
  tryCatchRuntimeEx body fun ex =>
    if ex.isMaxHeartbeat then return .timeout else return .error

/-- Mathlib theorems whose conclusion matches `type`'s, from Lean's own discrimination tree
(the index behind `exact?`). Only original declarations (not `Iff` directions). -/
def dtreeCandidates (type : Expr) (keep : Name → Bool) (k : Nat) : MetaM (Array Name) := do
  try
    withNewMCtxDepth <| forallTelescope type fun _ body => do
      let cs ← LibrarySearch.libSearchFindDecls body
      let mut out : Array Name := #[]
      for (n, m) in cs do
        if out.size >= k then break
        if m == .none && keep n && !out.contains n then out := out.push n
      return out
  catch _ => return #[]

/-- Boolean form of `checkOneStepCoversR`, kept for callers that need only the verdict. -/
def checkOneStepCovers (srcName : Name) (targetType : Expr) : MetaM Bool := do
  return (← checkOneStepCoversR srcName targetType).isCovered

/-- Roots of the modules that make up the pinned Mathlib and its dependencies. A constant from any
other module belongs to the audited project. -/
def mathlibSideRoots : List String :=
  ["Init", "Lean", "Std", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets",
   "Plausible", "ImportGraph", "LeanSearchClient"]

def isMathlibSideModule (m : Name) : Bool :=
  mathlibSideRoots.contains (m.getRoot.toString)

/-- Kernel replay of a Stage-3 witness. First checks that the statement and the witness mention only
constants from Mathlib and its dependencies; the kernel then sees only those constants and their
Mathlib-side dependencies, so the check is equivalent to one in an environment with only the
pinned Mathlib. Then re-checks `witness : type` in the kernel under its own heartbeat budget. -/
def replayWitness (lps : List Name) (type witness : Expr) (mathlibOnly : Bool := true) : CoreM String := do
  let env ← getEnv
  -- With `mathlibOnly`, every constant the statement or the witness mentions must come from a
  -- Mathlib-side module. The kernel only unfolds constants reachable from these, and a
  -- Mathlib-side constant only refers to Mathlib-side constants, so the check below is then
  -- the same as a check in an environment holding Mathlib alone.
  if mathlibOnly then
    let outside (c : Name) : Bool :=
      match env.getModuleIdxFor? c with
      | some idx => !isMathlibSideModule env.header.moduleNames[idx.toNat]!
      | none => true
    for c in type.getUsedConstants do
      if outside c then return s!"stmt_outside:{c}"
    for c in witness.getUsedConstants do
      if outside c then return s!"witness_outside:{c}"
  let decl := Declaration.thmDecl {
    name := `_leanmine_replay, levelParams := lps, type := type, value := witness }
  let opts : Options := Lean.Option.set ({} : Options) maxHeartbeats stage3HeartbeatBudget
  match Kernel.Environment.addDecl env.toKernelEnv opts decl with
  | .ok _ => return (if mathlibOnly then "ok" else "ok_full_env")
  | .error .deterministicTimeout => return "kernel_timeout"
  | .error _ => return "kernel_error"

/-- Unused-`Prop`-hypothesis audit on the elaborated proof term. Each binder is opened as a local
hypothesis before the next one is examined, so hypotheses whose types depend on earlier binders
(for example `(P : Prop) → P → True`) are classified correctly. A hypothesis is unused when the
proof's matching `fun` body does not refer to it. Instance-implicit binders are skipped. -/
def countUnusedPropHyps (type val : Expr) : MetaM (Nat × Nat) := do
  let rec go (fuel : Nat) (t v : Expr) (tot un : Nat) : MetaM (Nat × Nat) := do
    match fuel with
    | 0 => return (un, tot)
    | fuel + 1 =>
      match t, v with
      | .forallE n dom tb bi, .lam _ _ vb _ =>
        let isP ← try isProp dom catch _ => pure false
        let counts := isP && bi != .instImplicit
        let tot' := if counts then tot + 1 else tot
        let un' := if counts && !vb.hasLooseBVar 0 then un + 1 else un
        withLocalDecl n bi dom fun x => go fuel (tb.instantiate1 x) (vb.instantiate1 x) tot' un'
      | _, _ => return (un, tot)
  go 64 type val 0 0

def isStandardAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

/--
Fast memoized kernel axiom checker across all audited theorems:
walks each transitive dependency at most once across the entire environment,
returning the exact list of non-standard axioms (e.g. `sorryAx` or custom `axiom`).
-/
partial def collectNonStdAxiomsMemo (env : Environment) (root : Name)
    (memo : Std.HashMap Name (Array String))
    : Array String × Std.HashMap Name (Array String) :=
  match memo.get? root with
  | some cached => (cached, memo)
  | none =>
    -- Insert empty placeholder first to guard against any unexpected cycle
    let memo0 := memo.insert root #[]
    match env.constants.find? root with
    | none => (#[], memo0)
    | some (.axiomInfo _) =>
      let res := if isStandardAxiom root then #[] else #[root.toString]
      (res, memo0.insert root res)
    | some cinfo =>
      let deps := cinfo.type.getUsedConstants ++
        (match cinfo.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
      let (acc, memo1) := deps.foldl (init := (#[], memo0)) fun (bad, m) d =>
        let (sub, m') := collectNonStdAxiomsMemo env d m
        if sub.isEmpty then (bad, m')
        else
          let bad' := sub.foldl (fun b a => if b.contains a then b else b.push a) bad
          (bad', m')
      (acc, memo1.insert root acc)

/--
Stage-3 live Lean kernel / `MetaM` verification over candidate theorems:
  1. Bidirectional one-step subsumption against Stage-1 Top-k ∪ proof-body Mathlib theorem citations,
  2. Unused `Prop`-hypothesis check on the elaborated kernel proof term,
  3. Memoized kernel axiom audit verifying standard axioms only.
-/
unsafe def runStage3MetaMUnsafe
    (searchPathCsv : String)
    (thms : Array ThmRecord)
    (stage1 : Array Stage1Hit)
    (mathlibNames : Std.HashSet String)
    (targetModMap : Std.HashMap String String)
    (pureOnly : Bool := true) (v2 : Bool := false)
    : IO (Std.HashMap String MetaMVerdict × Std.HashMap String (List Name × Expr) × Std.HashMap String (Bool × Bool)) := do
  -- Collect distinct modules needed for selected candidates + their Stage-1 Mathlib targets
  let mut modSet : Std.HashSet String := {}
  let mut projModSet : Std.HashSet String := {}
  let mut selected : Array Nat := #[]
  for i in [:thms.size] do
    let t := thms[i]!
    if !pureOnly || t.pureSig then
      selected := selected.push i
      if !t.mod.isEmpty then
        modSet := modSet.insert t.mod
        projModSet := projModSet.insert t.mod
      if i < stage1.size then
        for tgt in stage1[i]!.topTargets do
          match targetModMap.get? tgt with
          | some tm => if !tm.isEmpty then modSet := modSet.insert tm
          | none    => pure ()
  if selected.isEmpty then return ({}, {}, {})
  Lean.enableInitializersExecution
  let mut extraPaths : List System.FilePath := []
  for p in searchPathCsv.splitOn ":" do
    let s := p.trimAscii.toString
    if !s.isEmpty then extraPaths := extraPaths ++ [System.FilePath.mk s]
  Lean.initSearchPath (← Lean.findSysroot) extraPaths
  let mut imports : Array Lean.Import := #[]
  for m in modSet.toList do
    imports := imports.push { module := parseName m }
  IO.println s!"[Stage 3] Importing {imports.size} modules (with typeclass exts) into live Lean kernel for {selected.size} candidates..."
  -- A project may define a name that a Mathlib module outside its import closure also defines
  -- (Carleson's `slice`, for example); then the joint import fails. Fall back to the project
  -- modules alone, as the reference checks did: targets outside their closure are then skipped
  -- and counted per theorem in `missingTargets`.
  let env ← try
      Lean.importModules imports {} (trustLevel := 1024) (loadExts := true)
    catch e =>
      IO.println s!"[Stage 3] Joint import failed ({e}); retrying with the {projModSet.size} project modules only. Targets outside their import closure are skipped and counted."
      let mut projImports : Array Lean.Import := #[]
      for m in projModSet.toList do
        projImports := projImports.push { module := parseName m }
      Lean.importModules projImports {} (trustLevel := 1024) (loadExts := true)
  let coreCtx : Core.Context := {
    fileName := "<leanmine>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000
  }
  let coreState : Core.State := { env := env }
  let act : MetaM (Std.HashMap String MetaMVerdict × Std.HashMap String (List Name × Expr) × Std.HashMap String (Bool × Bool)) := do
    let mut out : Std.HashMap String MetaMVerdict := {}
    let mut types : Std.HashMap String (List Name × Expr) := {}
    let mut axMemo : Std.HashMap Name (Array String) := {}
    let env ← getEnv
    let mut done : Nat := 0
    for idx in selected do
      let t := thms[idx]!
      let cName := parseName t.name
      match env.constants.find? cName with
      | some (.thmInfo ti) =>
        -- Build candidate pool = Stage-1 Top-k ∪ proof-body Mathlib theorem citations
        let mut pool : Array String := #[]
        let mut seenP : Std.HashSet String := {}
        if idx < stage1.size then
          for tgt in stage1[idx]!.topTargets do
            if !seenP.contains tgt then
              seenP := seenP.insert tgt
              pool := pool.push tgt
        for vd in t.valDeps do
          if mathlibNames.contains vd && !seenP.contains vd then
            seenP := seenP.insert vd
            pool := pool.push vd
        let mut exactH : Array String := #[]
        let mut coverH : Array String := #[]
        let mut genH   : Array String := #[]
        let mut nTimeout : Nat := 0
        let mut nError : Nat := 0
        let mut replay : Array String := #[]
        let mut nMissing : Nat := 0
        for tgtStr in pool do
          let tName := parseName tgtStr
          match env.constants.find? tName with
          | some (.thmInfo tInfo) =>
            -- forward: the Mathlib theorem proves the project statement
            let fwd ← checkOneStepCoversR tName ti.type
            let bwd ← checkOneStepCoversR cName tInfo.type
            for r in [fwd, bwd] do
              match r with
              | .timeout => nTimeout := nTimeout + 1
              | .error => nError := nError + 1
              | _ => pure ()
            match fwd, bwd with
            | .covered _, .covered _ => exactH := exactH.push tgtStr
            | .covered _, _ => coverH := coverH.push tgtStr
            | _, .covered _ => genH := genH.push tgtStr
            | _, _ => pure ()
            if let .covered w := fwd then
              let st ← replayWitness ti.levelParams ti.type w
              replay := replay.push s!"{tgtStr}|fwd|{st}"
            if let .covered w := bwd then
              -- the witness of a generalization is the project theorem itself: check it in the
              -- full environment
              let st ← replayWitness tInfo.levelParams tInfo.type w (mathlibOnly := false)
              replay := replay.push s!"{tgtStr}|bwd|{st}"
          | some _ => pure ()
          | none => nMissing := nMissing + 1
        -- v2: relations, discrimination-tree targets, graded transparency, missing instances
        let mut rels : Array String := #[]
        let mut v2c : Array String := #[]
        let mut miss : Array String := #[]
        let mut canonEq : Array String := #[]
        if v2 then
          if t.pureSig then types := types.insert t.name (ti.levelParams, ti.type)
          let keep (n : Name) : Bool := mathlibNames.contains n.toString
          let dt ← dtreeCandidates ti.type keep 16
          let mut dtNew : Array String := #[]
          for n in dt do
            let ns := n.toString
            if !seenP.contains ns && !dtNew.contains ns then dtNew := dtNew.push ns
          let myKey ← (try (some <$> canonKey ti.type) catch _ => pure none)
          for tgtStr in pool ++ dtNew do
            let tName := parseName tgtStr
            match env.constants.find? tName with
            | some (.thmInfo tInfo) =>
              let rel ← (try relate ti.type tInfo.type catch _ => pure {})
              if rel.kind != "other" then rels := rels.push s!"{tgtStr}|{rel.kind}|{rel.detail}"
              if rel.kind == "equiv" then
                if let some k := myKey then
                  let k2 ← (try (some <$> canonKey tInfo.type) catch _ => pure none)
                  if k2 == some k then canonEq := canonEq.push tgtStr
              if exactH.contains tgtStr || coverH.contains tgtStr then continue
              let isDt := dtNew.contains tgtStr
              -- one step at reducible: coverage for discrimination-tree targets, and the
              -- missing-instance diagnosis for all
              let mut found := false
              match ← checkGraded tName ti.type .reducible with
              | .covered w =>
                if isDt then
                  let st ← replayWitness ti.levelParams ti.type w
                  v2c := v2c.push s!"{tgtStr}|dtree|{st}"
                  found := true
              | .missingInst ty =>
                if miss.size < 4 then miss := miss.push s!"{tgtStr}|{← ser #[] ty}"
              | _ => pure ()
              -- higher transparency for pairs that anti-unify without differing constants
              if !found && ["equiv", "specialises", "hyps", "generalises"].contains rel.kind then
                for (tr, how) in [(TransparencyMode.instances, "instances"), (TransparencyMode.default, "default")] do
                  if found then break
                  match ← checkGraded tName ti.type tr with
                  | .covered w =>
                    let st ← replayWitness ti.levelParams ti.type w
                    v2c := v2c.push s!"{tgtStr}|{how}|{st}"
                    found := true
                  | _ => pure ()
            | _ => pure ()
        let (uProp, totProp) ← countUnusedPropHyps ti.type ti.value
        let (nonStd, axMemo') := collectNonStdAxiomsMemo env cName axMemo
        axMemo := axMemo'
        out := out.insert t.name {
          exactHits := exactH
          coverHits := coverH
          genHits := genH
          timeouts := nTimeout
          errors := nError
          missingTargets := nMissing
          poolSize := pool.size
          replay := replay
          unusedPropHyps := uProp
          totPropHyps := totProp
          hasNonStdAxiom := !nonStd.isEmpty
          nonStdAxioms := nonStd
          relations := rels
          v2Cover := v2c
          missingInst := miss
          canonEqual := canonEq
        }
      | _ => pure ()
      done := done + 1
      if done % 300 == 0 then
        IO.println s!"  [Stage 3] progress: {done}/{selected.size}"
        (← IO.getStdout).flush
    -- v4: `@[simp]` and docstring of every theorem (the project modules are all imported)
    let simpSt := Lean.Meta.simpExtension.getState env
    let mut flags : Std.HashMap String (Bool × Bool) := {}
    for t in thms do
      let n := parseName t.name
      let doc ← Lean.findDocString? env n
      flags := flags.insert t.name (simpSt.isLemma (.decl n), doc.isSome)
    return (out, types, flags)
  match ← (act.run {} {} |>.run coreCtx coreState).toIO' with
  | .ok ((res, _), _) => return res
  | .error e          =>
    IO.eprintln s!"[Stage 3] MetaM run failed: {← e.toMessageData.toString}"
    return ({}, {}, {})

@[implemented_by runStage3MetaMUnsafe]
opaque runStage3MetaM
    (searchPathCsv : String)
    (thms : Array ThmRecord)
    (stage1 : Array Stage1Hit)
    (mathlibNames : Std.HashSet String)
    (targetModMap : Std.HashMap String String)
    (pureOnly : Bool := true) (v2 : Bool := false)
    : IO (Std.HashMap String MetaMVerdict × Std.HashMap String (List Name × Expr) × Std.HashMap String (Bool × Bool))

/-- v2 Stage 3b: bounded library search (`exact?`'s engine) for the given statements, in an
environment that holds only the given Mathlib-side modules, so a proof found uses Mathlib alone.
Every proof is re-checked by the kernel. Returns name -> status (`ok`, `kernel_error`, ...). -/
unsafe def runExactSearchUnsafe (searchPathCsv : String) (mods : Array String)
    (goals : Array (String × List Name × Expr)) (hbBudget : Nat) : IO (Std.HashMap String String) := do
  if goals.isEmpty then return {}
  let mut extraPaths : List System.FilePath := []
  for p in searchPathCsv.splitOn ":" do
    let s := p.trimAscii.toString
    if !s.isEmpty then extraPaths := extraPaths ++ [System.FilePath.mk s]
  Lean.initSearchPath (← Lean.findSysroot) extraPaths
  let imports : Array Lean.Import := mods.map (fun m => { module := parseName m })
  IO.println s!"[Stage 3b] Importing {imports.size} Mathlib-side modules for library search on {goals.size} statements..."
  let env ← Lean.importModules imports {} (trustLevel := 1024) (loadExts := true)
  let coreCtx : Core.Context := {
    fileName := "<leanmine-exact>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 }
  let act : MetaM (Std.HashMap String String) := do
    let mut out : Std.HashMap String String := {}
    let mut i := 0
    for (nm, lps, ty) in goals do
      i := i + 1
      let initHb ← IO.getNumHeartbeats
      let st ← tryCatchRuntimeEx
        (withTheReader Core.Context
          (fun ctx => { ctx with initHeartbeats := initHb, maxHeartbeats := hbBudget * 1000 }) do
          withNewMCtxDepth do
            let g ← mkFreshExprMVar ty
            match ← LibrarySearch.librarySearch g.mvarId! with
            | none =>
              let w ← instantiateMVars g
              if w.hasMVar then return "open"
              let r ← replayWitness lps ty w
              return r
            | some _ => return "fail")
        (fun ex => return (if ex.isMaxHeartbeat then "timeout" else "error"))
      out := out.insert nm st
      if i % 50 == 0 then
        IO.println s!"  [Stage 3b] progress: {i}/{goals.size}"
        (← IO.getStdout).flush
    return out
  match ← (act.run {} {} |>.run coreCtx { env := env }).toIO' with
  | .ok ((res, _), _) => return res
  | .error e =>
    IO.eprintln s!"[Stage 3b] library search failed: {← e.toMessageData.toString}"
    return {}

@[implemented_by runExactSearchUnsafe]
opaque runExactSearch (searchPathCsv : String) (mods : Array String)
    (goals : Array (String × List Name × Expr)) (hbBudget : Nat) : IO (Std.HashMap String String)

end LeanMine
