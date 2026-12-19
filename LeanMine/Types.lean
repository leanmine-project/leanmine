import Lean

namespace LeanMine

/-- Stage-0 extracted kernel theorem record from compiled `.olean` artifacts -/
structure ThmRecord where
  name        : String
  mod         : String
  concl       : String
  consts      : Array String
  valDeps     : Array String
  proofNodes  : Nat
  sigNodes    : Nat
  arity       : Nat
  isGlue      : Bool := false
  nSigInt     : Nat  := 0
  nValInt     : Nat  := 0
  pureSig     : Bool := false
  inDeg       : Nat  := 0
  outDeg      : Nat  := 0
  /-- v2: instance-implicit binders of the statement. -/
  nInst       : Nat  := 0
  /-- v2: the theorem's module imports no project module. -/
  standalone  : Bool := false
  /-- v2: project constants of the statement / proof that are not portable (declared in a module
  that imports a project module). -/
  nSigNP      : Nat  := 0
  nValNP      : Nat  := 0
  /-- v2: a Mathlib name differs from this theorem's name in exactly one `_`-separated part. -/
  nameSibling : Bool := false
  /-- v4: universe parameters of the declaration. -/
  nULevels    : Nat  := 0
  /-- v4: statement binders whose type is a concrete number type (ℕ ℤ ℚ ℝ ℂ ℝ≥0 ℝ≥0∞). -/
  nConcrete   : Nat  := 0
  /-- v4: instance-implicit binders applied directly to a bound variable (e.g. `[Field K]`). -/
  nInstTVar   : Nat  := 0
  deriving Inhabited

/-- v2: module-level data read from the project's `.olean` headers. -/
structure ProjModuleInfo where
  /-- project module -> the modules it imports -/
  imports  : Std.HashMap String (Array String) := {}
  /-- project constant -> the module that declares it -/
  constMod : Std.HashMap String String := {}
  deriving Inhabited

/-- Lightweight target record for the Mathlib retrieval index. -/
structure TargetRecord where
  name   : String
  mod    : String := ""
  concl  : String
  consts : Array String
  deriving Inhabited

/-- Stage-1 retrieval result for a single candidate theorem. -/
structure Stage1Hit where
  bestConclCos : Float
  bestRawCos   : Float
  topTargets   : Array String
  deriving Inhabited

/-- Stage-2 cross-module near-clone deduplication summary. -/
structure Stage2Result where
  tau           : Float
  nTotal        : Nat
  nCloned       : Nat
  nClusters     : Nat
  nRedundant    : Nat
  isCloned      : Array Bool
  bestCloneCos  : Array Float
  clusterRep    : Array Nat
  deriving Inhabited

/-- Stage-3 live Lean `MetaM` & kernel audit verdict for one theorem. -/
structure MetaMVerdict where
  exactHits      : Array String := #[]
  coverHits      : Array String := #[]
  genHits        : Array String := #[]
  unusedPropHyps : Nat := 0
  totPropHyps    : Nat := 0
  hasNonStdAxiom : Bool := false
  nonStdAxioms   : Array String := #[]
  /-- One-step checks of this theorem's pool that hit the heartbeat limit (not counted as misses). -/
  timeouts       : Nat := 0
  /-- One-step checks that ended in another exception (for example the recursion limit). -/
  errors         : Nat := 0
  missingTargets : Nat := 0   -- pool targets absent from the Stage-3 environment
  poolSize       : Nat := 0
  /-- Kernel replay of each witness found: `"<target>|<direction>|<status>"`, with status `ok`,
  `outside:<constant>` (the statement or witness mentions a constant from outside Mathlib and its
  dependencies), `kernel_error` or `kernel_timeout`. -/
  replay         : Array String := #[]
  /-- v2: Mathlib theorems related to this one by anti-unification (`LeanMine.Relate`):
  `"<target>|<kind>|<detail>"`, kinds other than `other` only. -/
  relations      : Array String := #[]
  /-- v2: further kernel-checked coverage: `"<target>|<how>|<status>"` with `how` one of
  `dtree` (one step, target found by Lean's discrimination tree), `instances` / `default` (one step
  at that transparency), `exact?` (bounded library search, Mathlib-only environment). -/
  v2Cover        : Array String := #[]
  /-- v2: the conclusion matches a Mathlib theorem but one instance cannot be found:
  `"<target>|<instance type>"`. -/
  missingInst    : Array String := #[]
  /-- v2: Mathlib theorems with the same canonical statement key. -/
  canonEqual     : Array String := #[]
  deriving Inhabited

def MetaMVerdict.isSubsumedV2 (v : MetaMVerdict) : Bool :=
  !v.exactHits.isEmpty || !v.coverHits.isEmpty ||
  v.v2Cover.any (fun s => (s.splitOn "|").getLast! == "ok")

def MetaMVerdict.isSubsumed (v : MetaMVerdict) : Bool :=
  !v.exactHits.isEmpty || !v.coverHits.isEmpty

/-- CLI configuration for `lake exe leanmine`. -/
structure Config where
  projOleanDir    : String := ""
  mathlibOleanDir : String := ""
  projJsonl       : String := ""
  projDefsTxt     : String := ""
  mathlibJsonl    : String := ""
  searchPath      : String := ""
  outJson         : String := ""
  tau             : Float  := 0.95
  topk            : Nat    := 12
  maxDfPct        : Nat    := 15   -- constants in more than this % of Mathlib theorems are ignored
  topPrint        : Nat    := 25
  threads         : Nat    := 1
  tauSweep        : Bool   := false
  skipStage2      : Bool   := false
  runMetaM        : Bool   := false
  pureOnlyMetaM   : Bool   := true
  fullConstSelf   : Bool   := true
  stripPrefix     : String := ""
  /-- v2: comma-separated weights overriding `v2DefaultWeights` (development only). -/
  v2WeightsCsv    : String := ""
  /-- v2: run the structural and type-based checks in Stage 3. -/
  v2Struct        : Bool := false
  /-- v2: run bounded library search on this many top v2 candidates (0 = off). -/
  exactTop        : Nat := 0
  /-- v4: write the raw v4 features (and statement constants) of every theorem to this TSV. -/
  v4Dump          : String := ""
  /-- v4: write Mathlib theorem names, modules and statement constants to this TSV. -/
  v4DumpMathlib   : String := ""
  /-- v4: write `@[simp]` and docstring flags of every theorem to this TSV, then stop. -/
  v4Meta          : String := ""
  /-- v4: compute the learned scores and rankings. -/
  v4              : Bool := false
  /-- v4H: S3 inputs (TSV with exact floats). -/
  v4S3            : String := ""
  /-- v2: heartbeat budget (thousands) of one library search. -/
  exactHb         : Nat := 20000
  deriving Inhabited

def escJson (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n" |>.replace "\r" ""

def strArrJson (xs : Array String) : String := Id.run do
  let mut out := "["
  for i in [:xs.size] do
    if i > 0 then out := out ++ ","
    out := out ++ "\"" ++ escJson xs[i]! ++ "\""
  return out ++ "]"

end LeanMine
