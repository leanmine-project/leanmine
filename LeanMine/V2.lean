import Lean
import LeanMine.Types

/-!
# LeanMine v2 signals

Signals read from the compiled files in addition to v1's (benchmarks/v2/PLAN.md):

* `standalone`: the theorem's module imports no project module;
* portability: a project constant is portable if its module is standalone; `nSigNP` and `nValNP`
  count the statement's and the proof's project constants that are not portable;
* `nameSibling`: some Mathlib name has the same namespace and differs in exactly one
  `_`-separated part of the last component;
* `nInst` (Stage 0) and the Stage-1 similarity to the nearest Mathlib theorem.

The v2 score is a fixed linear combination of these signals, each standardised over the
project's theorems. The weights are fitted on the development projects only (Carleson and PFR)
and frozen before any held-out project is scored (benchmarks/v2/PROTOCOL.md).
-/

namespace LeanMine

/-- Compiler-generated or auxiliary constant names (also used to filter Mathlib names). -/
def isAuxConstName (s : String) : Bool :=
  let segs := s.splitOn "."
  let last := segs.getLast!
  s.startsWith "_private" || (s.splitOn "._").length > 1 || (s.splitOn ".mk.").length > 1 ||
  last == "eq_def" || last == "injEq" || last == "inj" || last == "sizeOf_spec" || last == "rec" ||
  last == "recOn" || last == "casesOn" || last == "below" || last == "brecOn" ||
  last.startsWith "noConfusion" ||
  ((last.startsWith "proof_" || last.startsWith "match_" || last.startsWith "eq_") &&
    (last.splitOn "_").getLast!.all Char.isDigit && !(last.splitOn "_").getLast!.isEmpty)

/-- Portability-aware provenance: `standalone`, `nSigNP`, `nValNP`. -/
def enrichPortability (thms : Array ThmRecord) (minfo : ProjModuleInfo) : Array ThmRecord := Id.run do
  let mut standaloneMod : Std.HashMap String Bool := {}
  for (m, imps) in minfo.imports.toList do
    standaloneMod := standaloneMod.insert m (!imps.any (fun i => minfo.imports.contains i))
  let portable (c : String) : Bool :=
    match minfo.constMod.get? c with
    | some m => standaloneMod.getD m false
    | none => false
  let isProj (c : String) : Bool := minfo.constMod.contains c
  let mut out : Array ThmRecord := Array.mkEmpty thms.size
  for t in thms do
    let mut seen : Std.HashSet String := {}
    let mut nS := 0
    for c in t.consts do
      if c != t.name && isProj c && !seen.contains c then
        seen := seen.insert c
        if !portable c then nS := nS + 1
    let mut seenV : Std.HashSet String := {}
    let mut nV := 0
    for c in t.valDeps do
      if c != t.name && isProj c && !isAuxConstName c && !seenV.contains c then
        seenV := seenV.insert c
        if !portable c then nV := nV + 1
    out := out.push { t with
      standalone := standaloneMod.getD t.mod false
      nSigNP := nS
      nValNP := nV }
  return out

/-- Split a constant name into its namespace and the `_`-separated parts of its last component. -/
def nameParts (s : String) : String × Array String :=
  let segs := s.splitOn "."
  let ns := ".".intercalate (segs.dropLast)
  (ns, (segs.getLast!.splitOn "_").toArray)

private def siblingKey (ns : String) (toks : Array String) (i : Nat) : String :=
  let pat := "_".intercalate ((toks.set! i "*").toList)
  ns ++ "|" ++ toString i ++ "|" ++ toString toks.size ++ "|" ++ pat

/-- Keys of all one-part substitutions of the (non-auxiliary) Mathlib names. -/
def mathlibSiblingKeys (mlNames : Std.HashSet String) : Std.HashSet String × Std.HashSet String := Id.run do
  let mut keys : Std.HashSet String := {}
  let mut clean : Std.HashSet String := {}
  for n in mlNames.toList do
    if isAuxConstName n then continue
    clean := clean.insert n
    let (ns, toks) := nameParts n
    for i in [:toks.size] do
      keys := keys.insert (siblingKey ns toks i)
  return (keys, clean)

def enrichNameSiblings (thms : Array ThmRecord) (mlNames : Std.HashSet String) : Array ThmRecord :=
  if mlNames.isEmpty then thms else
  let (keys, clean) := mathlibSiblingKeys mlNames
  thms.map fun t =>
    let (ns, toks) := nameParts t.name
    let hit := (List.range toks.size).any (fun i => keys.contains (siblingKey ns toks i))
    { t with nameSibling := hit && !clean.contains t.name }

/-- Names of the v2 features, in the order of the weights. -/
def v2FeatureNames : Array String :=
  #["standalone", "nsig_np", "nval_np", "name_sibling", "mathlib_cos", "n_inst", "proof_nodes"]

/-- Raw v2 features, oriented so that larger means "more likely upstreamable" on the development
projects; logarithms for counts. -/
def v2RawFeatures (t : ThmRecord) (s1 : Stage1Hit) : Array Float :=
  #[ if t.standalone then 1.0 else 0.0,
     -(Float.log (1.0 + Float.ofNat t.nSigNP)),
     -(Float.log (1.0 + Float.ofNat t.nValNP)),
     if t.nameSibling then 1.0 else 0.0,
     s1.bestRawCos,
     -(Float.ofNat t.nInst),
     -(Float.log (1.0 + Float.ofNat t.proofNodes)) ]

/-- Frozen weights (benchmarks/v2/PROTOCOL.md, part B): class-balanced L2 logistic regression on
the standardised features of Carleson and PFR, each project and class weighted equally
(`scoreboard.py fit v2c`). No held-out data was used. -/
def v2DefaultWeights : Array Float := #[0.548, 2.467, 1.061, 0.414, 0.717, -0.172, -0.174]

/-- Standardised features (per project) and the v2 score of every theorem. -/
def v2Scores (thms : Array ThmRecord) (stage1 : Array Stage1Hit) (weights : Array Float)
    : Array (Array Float) × Array Float := Id.run do
  let empty : Stage1Hit := { bestConclCos := 0.0, bestRawCos := 0.0, topTargets := #[] }
  let raw := (Array.range thms.size).map fun i =>
    v2RawFeatures thms[i]! (if i < stage1.size then stage1[i]! else empty)
  let k := v2FeatureNames.size
  let n := Float.ofNat (max 1 thms.size)
  let mut means : Array Float := Array.mkEmpty k
  let mut sds : Array Float := Array.mkEmpty k
  for j in [:k] do
    let m := raw.foldl (fun acc r => acc + r[j]!) 0.0 / n
    let v := raw.foldl (fun acc r => acc + (r[j]! - m) * (r[j]! - m)) 0.0 / n
    means := means.push m
    sds := sds.push (if v > 0.0 then Float.sqrt v else 1.0)
  let z := raw.map fun r => (Array.range k).map fun j => (r[j]! - means[j]!) / sds[j]!
  let scores := z.map fun zr => (Array.range k).foldl (fun acc j => acc + weights.getD j 0.0 * zr[j]!) 0.0
  return (z, scores)

/-- v2 ranking: covered theorems last, then glue, then the score (higher first), then name. -/
def rankV2 (thms : Array ThmRecord) (verdicts : Std.HashMap String MetaMVerdict) (scores : Array Float)
    : Array Nat :=
  let idxs := (Array.range thms.size)
  idxs.qsort fun a b =>
    let ta := thms[a]!
    let tb := thms[b]!
    let ca := if (verdicts.getD ta.name {}).isSubsumedV2 then 0 else 1
    let cb := if (verdicts.getD tb.name {}).isSubsumedV2 then 0 else 1
    if ca != cb then ca > cb
    else
      let ga := if ta.isGlue then 0 else 1
      let gb := if tb.isGlue then 0 else 1
      if ga != gb then ga > gb
      else if scores[a]! != scores[b]! then scores[a]! > scores[b]!
      else ta.name > tb.name

/-! ## v3: the authors' upstreaming folder

A module belongs to the upstreaming folder when its name component directly under the project root
is `Mathlib`, `ForMathlib`, `ToMathlib`, `MathlibExtra` or `MathlibExtras` (any case): the same rule
that names the folders of the v3 control projects. v3 ranks by folder tier first (in the folder and
importing no project module; in the folder; outside), then by the v2 score, when the project has
such a folder, and as v2 otherwise. -/

def upstreamFolderNames : List String := ["mathlib", "formathlib", "tomathlib", "mathlibextra", "mathlibextras"]

def isUpstreamFolderModule (mod : String) : Bool :=
  match mod.splitOn "." with
  | _ :: c :: _ => upstreamFolderNames.contains c.toLower
  | _ => false

def folderTier (t : ThmRecord) : Nat :=
  if isUpstreamFolderModule t.mod then (if t.standalone then 2 else 1) else 0

def rankV3 (thms : Array ThmRecord) (verdicts : Std.HashMap String MetaMVerdict) (scores : Array Float)
    : Array Nat :=
  if !thms.any (fun t => isUpstreamFolderModule t.mod) then rankV2 thms verdicts scores else
  (Array.range thms.size).qsort fun a b =>
    let ta := thms[a]!
    let tb := thms[b]!
    let ca := if (verdicts.getD ta.name {}).isSubsumedV2 then 0 else 1
    let cb := if (verdicts.getD tb.name {}).isSubsumedV2 then 0 else 1
    if ca != cb then ca > cb
    else if folderTier ta != folderTier tb then folderTier ta > folderTier tb
    else
      let ga := if ta.isGlue then 0 else 1
      let gb := if tb.isGlue then 0 else 1
      if ga != gb then ga > gb
      else if scores[a]! != scores[b]! then scores[a]! > scores[b]!
      else ta.name > tb.name

end LeanMine
