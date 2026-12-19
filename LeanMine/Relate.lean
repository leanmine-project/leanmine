import Lean

/-!
# LeanMine v2: how a project statement relates to a Mathlib statement

Two structural tools on elaborated statements (benchmarks/v2/PLAN.md, items 6 and 8):

* `canonKey`: a canonical string for a statement, invariant under renaming of bound variables,
  the order of hypotheses, `≥`/`>` versus `≤`/`<`, `¬ a = b` versus `a ≠ b`, curried versus
  conjunctive hypotheses, and the instance arguments chosen by elaboration. Equal keys mean the
  same statement up to these changes.
* `relate`: first-order anti-unification of the conclusions of two statements, with the
  variables of either side as generalisable positions, followed by a comparison of the
  hypotheses. The differing positions are classified, and the pair gets a relation:
  `equiv`, `specialises` (the project statement is an instance of the Mathlib one),
  `generalises`, `sibling` (one constant differs, as `Ico`/`Ioc` or `≤`/`<`), `transport` (only
  number types differ, as `ℝ≥0`/`ℝ≥0∞`), `additive` (every differing constant is the additive
  form of the other, as `HMul.hMul`/`HAdd.hAdd` or `Finset.prod`/`Finset.sum`, the pairs that
  `to_additive` produces), `dual` (every differing constant is the order dual of the other, as
  `⊔`/`⊓` or `Set.Ici`/`Set.Iic`), `hyps` (same conclusion, hypotheses differ) or `other`.

Neither tool proves anything; the relations are checked by proof search in Stage 3.
-/

open Lean Meta

namespace LeanMine

/-- Number types whose exchange makes two statements transport siblings. -/
def carrierTypes : List Name :=
  [`Nat, `Int, `Rat, `Real, `Complex, `NNReal, `ENNReal, `EReal]

private def mulToks : List String := ["mul", "one", "inv", "div", "prod", "pow"]
private def addToks : List String := ["add", "zero", "neg", "sub", "sum", "nsmul", "zsmul", "smul"]

private def stripToks (s : String) (toks : List String) : String :=
  toks.foldl (fun acc t => acc.replace t "") s

/-- `a` and `b` are a multiplicative/additive pair: with the multiplicative tokens removed from
one name and the additive tokens from the other (lower case), the names agree. -/
def isAdditivePair (a b : Name) : Bool :=
  let sa := a.toString.toLower
  let sb := b.toString.toLower
  sa != sb &&
  (stripToks sa mulToks == stripToks sb addToks || stripToks sb mulToks == stripToks sa addToks)

/-- Order-dual constants. -/
def dualPairs : List (Name × Name) :=
  [(`Max.max, `Min.min), (`Sup.sup, `Inf.inf), (`SemilatticeSup.sup, `SemilatticeInf.inf),
   (`Top.top, `Bot.bot), (`Set.Ici, `Set.Iic), (`Set.Ioi, `Set.Iio), (`Finset.Ici, `Finset.Iic),
   (`Finset.Ioi, `Finset.Iio), (`iSup, `iInf), (`sSup, `sInf), (`Monotone, `Antitone),
   (`StrictMono, `StrictAnti), (`IsLUB, `IsGLB), (`upperBounds, `lowerBounds),
   (`BddAbove, `BddBelow), (`IsGreatest, `IsLeast), (`Filter.atTop, `Filter.atBot)]

def isDualPair (a b : Name) : Bool :=
  dualPairs.any (fun (x, y) => (a == x && b == y) || (a == y && b == x))

/-- Rewrite `≥`, `>` and `¬ a = b` to `≤`, `<` and `a ≠ b`. -/
partial def normRel (e : Expr) : Expr :=
  match e with
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs.map normRel
    match fn, args.size with
    | .const ``GE.ge us, 4 => mkAppN (.const ``LE.le us) #[args[0]!, args[1]!, args[3]!, args[2]!]
    | .const ``GT.gt us, 4 => mkAppN (.const ``LT.lt us) #[args[0]!, args[1]!, args[3]!, args[2]!]
    | .const ``Not _, 1 =>
      let a := args[0]!
      if a.isAppOfArity ``Eq 3 then
        let ea := a.getAppArgs
        match a.getAppFn with
        | .const _ us => mkAppN (.const ``Ne us) #[ea[0]!, ea[1]!, ea[2]!]
        | _ => mkAppN fn args
      else mkAppN fn args
    | _, _ => mkAppN fn args
  | .forallE n d b bi => .forallE n (normRel d) (normRel b) bi
  | .lam n d b bi => .lam n (normRel d) (normRel b) bi
  | .mdata _ b => normRel b
  | _ => e

/-- Serialise an expression: free variables by their index in `vars`, instance-implicit
arguments of constant heads replaced by `_i`, universe levels dropped. -/
partial def ser (vars : Array Expr) (e : Expr) : MetaM String := do
  match e with
  | .fvar _ => return match vars.findIdx? (· == e) with | some i => s!"v{i}" | none => "v?"
  | .bvar i => return s!"#{i}"
  | .const n _ => return n.toString
  | .sort _ => return "Sort"
  | .lit (.natVal n) => return toString n
  | .lit (.strVal s) => return s!"\"{s}\""
  | .mdata _ b => ser vars b
  | .proj s i b => return s!"(proj {s} {i} {← ser vars b})"
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let mut skip : Array Bool := Array.replicate args.size false
    if fn.isConst then
      try
        let info ← getFunInfoNArgs fn args.size
        for i in [:min info.paramInfo.size args.size] do
          if info.paramInfo[i]!.isInstImplicit then skip := skip.set! i true
      catch _ => pure ()
    let mut parts : Array String := #[← ser vars fn]
    for i in [:args.size] do
      if skip[i]! then parts := parts.push "_i"
      else parts := parts.push (← ser vars args[i]!)
    return "(" ++ " ".intercalate parts.toList ++ ")"
  | .lam _ d b _ => return s!"(λ {← ser vars d}. {← ser vars b})"
  | .forallE _ d b _ => return s!"(∀ {← ser vars d}. {← ser vars b})"
  | .letE _ t v b _ => return s!"(let {← ser vars t} {← ser vars v}. {← ser vars b})"
  | _ => return "?"

/-- Split conjunctive hypotheses `A ∧ B` into `A`, `B`. -/
partial def splitAnd (e : Expr) : Array Expr :=
  if e.isAppOfArity ``And 2 then splitAnd e.appFn!.appArg! ++ splitAnd e.appArg! else #[e]

/-- The opened form of a statement: data binders, hypotheses (conjunctions split), conclusion. -/
structure Opened where
  vars  : Array Expr   -- all binders (fvars), in order
  data  : Array Expr   -- non-Prop, non-instance binders
  hyps  : Array Expr   -- Prop hypotheses' types, normalised
  concl : Expr         -- normalised conclusion

/-- Open a statement at reducible transparency and run `k` on it. -/
def withOpened {α} (type : Expr) (k : Opened → MetaM α) : MetaM α :=
  withReducible <| forallTelescopeReducing type fun xs body => do
    let mut data : Array Expr := #[]
    let mut hyps : Array Expr := #[]
    for x in xs do
      let ty ← inferType x
      let ld ← x.fvarId!.getDecl
      if ← isProp ty then
        for h in splitAnd (normRel (← instantiateMVars ty)) do hyps := hyps.push h
      else if !ld.binderInfo.isInstImplicit then
        data := data.push x
    k { vars := xs, data := data, hyps := hyps, concl := normRel (← instantiateMVars body) }

/-- Canonical key of a statement (see the module docstring). Variables are numbered by first
occurrence in the conclusion, then in the hypotheses sorted by their variable-free shape. -/
def canonKey (type : Expr) : MetaM String :=
  withOpened type fun o => do
    -- order variables: first occurrence in the conclusion, then in the sorted hypotheses
    let shape (e : Expr) : MetaM String := ser #[] e
    let mut hs : Array (String × Expr) := #[]
    for h in o.hyps do hs := hs.push (← shape h, h)
    hs := hs.qsort (fun a b => a.1 < b.1)
    let mut order : Array Expr := #[]
    let collect (e : Expr) (acc : Array Expr) : Array Expr :=
      (Lean.collectFVars {} e).fvarIds.foldl (fun acc fv =>
        let x := Expr.fvar fv
        if acc.contains x || !o.vars.contains x then acc else acc.push x) acc
    order := collect o.concl order
    for (_, h) in hs do order := collect h order
    for x in o.data do if !order.contains x then order := order.push x
    let c ← ser order o.concl
    let mut hstrs : Array String := #[]
    for (_, h) in hs do hstrs := hstrs.push (← ser order h)
    let mut dstrs : Array String := #[]
    for x in order do dstrs := dstrs.push (← ser order (← inferType x))
    return s!"{c} | {" & ".intercalate (hstrs.qsort (· < ·)).toList} | {" , ".intercalate dstrs.toList}"

/-- One differing position found by anti-unification. -/
inductive Diff where
  | spec         -- a Mathlib variable meets a project term: the project statement is more specific
  | gen          -- a project variable meets a Mathlib term: the project statement is more general
  | const (a b : Name)
  | lit (a b : Nat)
  | varClash     -- a variable is matched with two different counterparts
  | struct       -- different shapes
  deriving Inhabited, BEq

structure AUState where
  /-- project variable ↦ Mathlib variable (or term) it was matched with -/
  pmap  : Array (Expr × Expr) := #[]
  /-- Mathlib variable ↦ project term -/
  lmap  : Array (Expr × Expr) := #[]
  diffs : Array Diff := #[]
  steps : Nat := 0

/-- First-order anti-unification of a project expression `a` (variables `pv`) with a Mathlib
expression `b` (variables `lv`). Instance-implicit arguments are skipped. -/
partial def au (pv lv : Array Expr) (a b : Expr) : StateT AUState MetaM Unit := do
  let s ← get
  if s.steps > 4000 || s.diffs.size > 16 then return
  set { s with steps := s.steps + 1 }
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then return
  let aVar := a.isFVar && pv.contains a
  let bVar := b.isFVar && lv.contains b
  if bVar then
    let s ← get
    match s.lmap.find? (·.1 == b) with
    | some (_, t) => if t != a then modify fun s => { s with diffs := s.diffs.push .varClash }
    | none =>
      modify fun s => { s with lmap := s.lmap.push (b, a) }
      if !aVar then modify fun s => { s with diffs := s.diffs.push .spec }
      else
        -- a project variable that already stands for another Mathlib variable identifies the
        -- two: the project statement is an instance of the Mathlib one
        match s.pmap.find? (·.1 == a) with
        | some (_, b') => if b' != b then modify fun s => { s with diffs := s.diffs.push .spec }
        | none => modify fun s => { s with pmap := s.pmap.push (a, b) }
    return
  if aVar then
    let s ← get
    match s.pmap.find? (·.1 == a) with
    | some (_, t) => if t != b then modify fun s => { s with diffs := s.diffs.push .varClash }
    | none => modify fun s => { s with diffs := s.diffs.push .gen, pmap := s.pmap.push (a, b) }
    return
  match a, b with
  | .const n _, .const m _ => if n != m then modify fun s => { s with diffs := s.diffs.push (.const n m) }
  | .app .., .app .. =>
    let fa := a.getAppFn
    let fb := b.getAppFn
    let xa := a.getAppArgs
    let xb := b.getAppArgs
    if xa.size != xb.size then
      modify fun s => { s with diffs := s.diffs.push .struct }
      return
    au pv lv fa fb
    let mut skip : Array Bool := Array.replicate xa.size false
    if fa.isConst then
      try
        let info ← getFunInfoNArgs fa xa.size
        for i in [:min info.paramInfo.size xa.size] do
          if info.paramInfo[i]!.isInstImplicit then skip := skip.set! i true
      catch _ => pure ()
    for i in [:xa.size] do
      if !skip[i]! then au pv lv xa[i]! xb[i]!
  | .forallE _ d1 b1 _, .forallE _ d2 b2 _ => au pv lv d1 d2; au pv lv b1 b2
  | .lam _ d1 b1 _, .lam _ d2 b2 _ => au pv lv d1 d2; au pv lv b1 b2
  | .lit (.natVal n1), .lit (.natVal n2) =>
    if n1 != n2 then modify fun s => { s with diffs := s.diffs.push (.lit n1 n2) }
  | .lit l1, .lit l2 => if l1 != l2 then modify fun s => { s with diffs := s.diffs.push .struct }
  | _, _ => modify fun s => { s with diffs := s.diffs.push .struct }

/-- Relation of a project statement to a Mathlib statement, with the differing constants. -/
structure Relation where
  kind   : String := "other"
  detail : String := ""
  deriving Inhabited

/-- Classify the relation of `pType` (project) to `lType` (Mathlib). -/
def relate (pType lType : Expr) : MetaM Relation := do
  withOpened pType fun p => withOpened lType fun l => do
    let ((), st0) ← (au p.vars l.vars p.concl l.concl).run {}
    -- hypotheses: each Mathlib hypothesis is matched with the first unused project hypothesis
    -- that anti-unifies with it under the variable matching so far without a difference
    -- (variables seen only in hypotheses are matched here)
    let mut st := st0
    let mut usedP : Array Bool := Array.replicate p.hyps.size false
    let mut lMissing := 0   -- Mathlib hypotheses the project statement does not have
    for hl in l.hyps do
      let mut matched := false
      for j in [:p.hyps.size] do
        if matched then break
        if usedP[j]! then continue
        let ((), st') ← (au p.vars l.vars p.hyps[j]! hl).run st
        if st'.diffs.size == st.diffs.size then
          st := st'
          usedP := usedP.set! j true
          matched := true
      if !matched then lMissing := lMissing + 1
    let pExtra := (usedP.filter (fun b => !b)).size
    let consts := st.diffs.filterMap fun | .const a b => some (a, b) | _ => none
    let nSpec := (st.diffs.filter (· == .spec)).size
    let nGen := (st.diffs.filter (· == .gen)).size
    let lits := st.diffs.filterMap fun | .lit a b => some (a, b) | _ => none
    let litsAdd := lits.all (fun (a, b) => (a == 1 && b == 0) || (a == 0 && b == 1))
    let nOther := (st.diffs.filter (fun d => d == .struct || d == .varClash)).size
    let detail := ", ".intercalate (consts.toList.map (fun (a, b) => s!"{a}/{b}"))
    let kind :=
      if nOther > 0 then "other"
      else if !lits.isEmpty then
        (if litsAdd && nSpec == 0 && nGen == 0 && consts.all (fun (a, b) => isAdditivePair a b)
         then "additive" else "other")
      else if consts.isEmpty then
        if nSpec == 0 && nGen == 0 && lMissing == 0 && pExtra == 0 then "equiv"
        else if nGen == 0 && lMissing == 0 then "specialises"     -- project = Mathlib + instantiation/extra hyps
        else if nSpec == 0 && pExtra == 0 then "generalises"
        else if nSpec == 0 && nGen == 0 then "hyps"
        else "other"
      else if consts.all (fun (a, b) => carrierTypes.contains a && carrierTypes.contains b) then "transport"
      else if nSpec == 0 && nGen == 0 && consts.all (fun (a, b) => isAdditivePair a b) then "additive"
      else if nSpec == 0 && nGen == 0 && consts.all (fun (a, b) => isDualPair a b) then "dual"
      else if consts.size == 1 && nSpec == 0 && nGen == 0 then "sibling"
      else "other"
    return { kind := kind, detail := detail ++ s!" [hyps -{lMissing} +{pExtra}]" }

end LeanMine
