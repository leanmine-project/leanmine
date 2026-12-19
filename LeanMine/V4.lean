import Lean
import LeanMine.Types
import LeanMine.V2
import LeanMine.MetaM

namespace LeanMine

def v4Cols : Array String :=
  #["last_len", "n_parts", "n_consts", "ns_in_ml", "ns_ml_count", "ns_new", "ns_proj_count", "dir_in_ml",
    "suffix_len", "leaf_basic", "mod_mean_v2", "mod_max_v2", "mod_size", "n_ulevels", "n_concrete",
    "n_inst_tvar", "ml_like"]

/-- The name without its last `.`-component (`""` for a root name). -/
def namespaceOf (name : String) : String :=
  let cs := name.splitOn "."
  if cs.length ≤ 1 then "" else ".".intercalate cs.dropLast

def lastComponent (name : String) : String :=
  (name.splitOn ".").getLast!

/-- Module path components after the root and after an upstreaming folder component. -/
def relModulePath (mod : String) : List String :=
  match mod.splitOn "." with
  | _ :: c :: rest => if upstreamFolderNames.contains c.toLower then rest else c :: rest
  | _ => []

private def boolF (b : Bool) : Float := if b then 1.0 else 0.0

/-- Raw v4 features, one row per theorem, columns as `v4Cols`. -/
def v4Features (thms : Array ThmRecord) (mlTargets : Array TargetRecord) (v2sc : Array Float)
    : Array (Array Float) := Id.run do
  -- Mathlib namespaces (theorem counts), directories and module-name suffixes
  let mut mlNs : Std.HashMap String Nat := {}
  let mut mlMods : Std.HashSet String := {}
  for t in mlTargets do
    let ns := namespaceOf t.name
    mlNs := mlNs.insert ns (mlNs.getD ns 0 + 1)
    mlMods := mlMods.insert t.mod
  let mut mlDirs : Std.HashSet String := {}
  let mut mlSuffixes : Std.HashSet String := {}
  for m in mlMods.toArray do
    let cs := (m.splitOn ".").drop 1
    for k in [1:cs.length] do
      mlDirs := mlDirs.insert (".".intercalate (cs.take k))
    for k in [1:cs.length + 1] do
      mlSuffixes := mlSuffixes.insert (".".intercalate (cs.drop (cs.length - k)))
  -- constant document frequencies in Mathlib and project statements (Mathlib-likeness)
  let mut mlDf : Std.HashMap String Nat := {}
  for t in mlTargets do
    let mut seen : Std.HashSet String := {}
    for c in t.consts do
      if !seen.contains c then
        seen := seen.insert c
        mlDf := mlDf.insert c (mlDf.getD c 0 + 1)
  let mut prDf : Std.HashMap String Nat := {}
  for t in thms do
    let mut seen : Std.HashSet String := {}
    for c in t.consts do
      if !seen.contains c then
        seen := seen.insert c
        prDf := prDf.insert c (prDf.getD c 0 + 1)
  let nMlF := mlTargets.size.toFloat + 1.0
  let nPrF := thms.size.toFloat  -- (thms.size - 1) other statements + 1
  -- project namespaces and modules
  let mut projNs : Std.HashMap String Nat := {}
  let mut modSum : Std.HashMap String Float := {}
  let mut modMax : Std.HashMap String Float := {}
  let mut modN : Std.HashMap String Nat := {}
  for i in [:thms.size] do
    let t := thms[i]!
    let ns := namespaceOf t.name
    projNs := projNs.insert ns (projNs.getD ns 0 + 1)
    let s := v2sc.getD i 0.0
    modSum := modSum.insert t.mod (modSum.getD t.mod 0.0 + s)
    modMax := modMax.insert t.mod (match modMax.get? t.mod with | some m => if s > m then s else m | none => s)
    modN := modN.insert t.mod (modN.getD t.mod 0 + 1)
  let mut out : Array (Array Float) := Array.mkEmpty thms.size
  for t in thms do
    let last := lastComponent t.name
    let ns := namespaceOf t.name
    let nMl := mlNs.getD ns 0
    let rel := relModulePath t.mod
    let dir := rel.dropLast
    let mut suf := 0
    for k in [1:rel.length + 1] do
      if mlSuffixes.contains (".".intercalate (rel.drop (rel.length - k))) then suf := k
    let leaf := rel.getLastD ""
    let n := modN.getD t.mod 1
    let mut seenC : Std.HashSet String := {}
    let mut llSum := 0.0
    for c in t.consts do
      if !seenC.contains c then
        seenC := seenC.insert c
        let a := (mlDf.getD c 0).toFloat + 0.5
        let b := ((prDf.getD c 1) - 1).toFloat + 0.5
        llSum := llSum + (Float.log (a / nMlF) - Float.log (b / nPrF))
    let mlLike := if seenC.size == 0 then 0.0 else llSum / seenC.size.toFloat
    out := out.push #[
      last.length.toFloat, (last.splitOn "_").length.toFloat, t.consts.size.toFloat,
      boolF (nMl > 0), nMl.toFloat, boolF (nMl == 0 && ns != ""), (projNs.getD ns 0).toFloat,
      boolF (!dir.isEmpty && mlDirs.contains (".".intercalate dir)), suf.toFloat,
      boolF (leaf == "Basic" || leaf == "Defs"),
      modSum.getD t.mod 0.0 / n.toFloat, modMax.getD t.mod 0.0, n.toFloat,
      t.nULevels.toFloat, t.nConcrete.toFloat, t.nInstTVar.toFloat, mlLike]
  return out

/-- Exact decimal form of a float for the dumps: `<sign><integer mantissa>p<binary exponent>`,
i.e. x = mantissa * 2^exponent (`Float.toString` keeps only six decimals). -/
def exactFloatStr (x : Float) : String :=
  if x == 0.0 then "0p0" else
    let (m, e) := x.frExp
    let neg := m < 0.0
    let mi := (Float.scaleB (if neg then -m else m) 53).toUInt64
    s!"{if neg then "-" else ""}{mi}p{e - 53}"

private def fmtRaw (x : Float) : String := exactFloatStr x

/-- `--v4-dump`: the raw features as a TSV (name, mod, v2_score, v2's z-features, then `v4Cols`). -/
def writeV4Dump (path : String) (thms : Array ThmRecord) (feats : Array (Array Float))
    (v2sc : Array Float) (v2z : Array (Array Float)) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  let zCols := ["z_standalone", "z_nsig_np", "z_nval_np", "z_name_sibling", "z_mathlib_cos", "z_n_inst",
    "z_proof_nodes"]
  h.putStrLn ("\t".intercalate (["name", "mod", "v2_score"] ++ zCols ++ v4Cols.toList ++ ["consts"]))
  for i in [:thms.size] do
    let t := thms[i]!
    let row := [t.name, t.mod, fmtRaw (v2sc.getD i 0.0)] ++ ((v2z.getD i #[]).toList.map fmtRaw)
      ++ ((feats.getD i #[]).toList.map fmtRaw) ++ [" ".intercalate t.consts.toList]
    h.putStrLn ("\t".intercalate row)

/-- `--v4-dump-mathlib`: Mathlib theorem names, modules and statement constants (label-free training
data for the Mathlib-likeness model). -/
def writeV4MathlibDump (path : String) (mlTargets : Array TargetRecord) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  for t in mlTargets do
    h.putStrLn s!"{t.name}\t{t.mod}\t{" ".intercalate t.consts.toList}"

/-- `@[simp]` and docstring of every theorem, from the imported project environment (the project
modules and, through them, Mathlib). Stage 3 computes the same flags in its own environment. -/
def v4MetaFlags (searchPath : String) (thms : Array ThmRecord) : IO (Std.HashMap String (Bool × Bool)) := do
  let mut extraPaths : List System.FilePath := []
  for p in searchPath.splitOn ":" do
    let s := p.trimAscii.toString
    if !s.isEmpty then extraPaths := extraPaths ++ [System.FilePath.mk s]
  Lean.initSearchPath (← Lean.findSysroot) extraPaths
  let mut mods : Std.HashSet String := {}
  for t in thms do
    mods := mods.insert t.mod
  let mut imports : Array Lean.Import := #[]
  for m in mods.toList do
    imports := imports.push { module := parseName m }
  let env ← Lean.importModules imports {} (trustLevel := 1024) (loadExts := true)
  let simpSt := Lean.Meta.simpExtension.getState env
  let mut flags : Std.HashMap String (Bool × Bool) := {}
  for t in thms do
    let n := parseName t.name
    let doc ← Lean.findDocString? env n
    flags := flags.insert t.name (simpSt.isLemma (.decl n), doc.isSome)
  return flags

/-- `--v4-meta`: the flags of `v4MetaFlags` as a TSV. -/
def writeV4MetaDump (path : String) (searchPath : String) (thms : Array ThmRecord) : IO Unit := do
  let flags ← v4MetaFlags searchPath thms
  let h ← IO.FS.Handle.mk path .write
  h.putStrLn "name\thas_simp\thas_doc"
  for t in thms do
    let (isSimp, hasDoc) := flags.getD t.name (false, false)
    h.putStrLn s!"{t.name}\t{if isSimp then 1 else 0}\t{if hasDoc then 1 else 0}"

end LeanMine
