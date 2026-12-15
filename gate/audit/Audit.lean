import Lean
/-!
Mechanical trust audit (12-11). Usage (from proofs/):
  LEAN_PATH=. lean --run ../kernel/audit/Audit.lean MODLIST NAMES OUT   (or kernel/audit/run.sh)
MODLIST: module names to import (one per line, e.g. CR.Game); NAMES: ledger theorem names (one per line,
as in ledger.tsv column 4). OUT: TSV `name  full  class  loopConsts  guards  islandConsts`.
L = definitions in the transitive closure (over definition values) of the loop entry CR.Gm.lrun /
CR.GameLeaveAll.lrun (whichever exists). Statement constants = Expr.getUsedConstants of the theorem's type.
class (v2, 12-11): loop = the statement speaks about a loop state (Game/WG/CS/PS/FC/FS/CC/S) AND mentions a definition in L
(or a builder of the loop's Rules/RCtx/SAct/EffI: card data) whose type mentions such a state; helper = only stateless L helpers;
old v1 text: loop (a project definition in L that is not a structure projection/constructor in the statement),
guarded (loop, and a hypothesis empties a continuous-effect / replacement STORE reader (isStore): lsAll*, rowsT, txtRows,
*effs, kwEffsOf, RCtx.reps ...; other `= none`/`= []` hypotheses are cases, not guards),
island (project definitions in the statement, none in L), unknown (name not resolved / no project def).
-/
open Lean

def isProj (env : Environment) (n : Name) : Bool :=
  (env.getProjectionFnInfo? n).isSome || (match env.find? n with
    | some (.ctorInfo _) | some (.inductInfo _) | some (.recInfo _) | some (.quotInfo _) => true
    | _ => false) || n.isInternal

def isProjectDef (env : Environment) (n : Name) : Bool :=
  (`CR).isPrefixOf n && !isProj env n && (match env.find? n with
    | some (.defnInfo _) | some (.opaqueInfo _) | some (.axiomInfo _) => true | _ => false)

partial def closure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      match env.find? n with
      | some (.defnInfo d) => todo := d.value.getUsedConstants.toList ++ d.type.getUsedConstants.toList ++ todo
      | some (.opaqueInfo d) => todo := d.value.getUsedConstants.toList ++ todo
      | some (.ctorInfo c) => todo := c.type.getUsedConstants.toList ++ todo
      | some (.inductInfo i) => todo := i.ctors ++ todo
      | _ => pure ()
  return seen

def lastK (n : Name) (k : Nat) : String :=
  let cs := n.components.map toString
  ".".intercalate (cs.drop (cs.length - k))

/-- last name component -/
def lastC (n : Name) : String := match n with | .str _ s => s | _ => ""

/-- a reader of the continuous-effect / replacement STORE (12-11 v2): an empty value of it is a restriction
(no effects of that kind), not a case of the rule. Everything else equated to []/none (findBf = none,
drawL = none, downOf = none ...) is a case split and does not count as a guard. -/
def isStore (n : Name) : Bool :=
  let s := lastC n
  ["lsAll", "lsAllC", "lsAllK", "lsAllP", "lsAllPl", "rowsT", "txtRows", "desEff", "kwEffsOf", "kwPEffsOf",
   "colEffs", "reps", "ext", "ctleffs", "uOwn", "uOwnOf", "uRows", "txt"].contains s || s.endsWith "effs" || s.endsWith "EffsOf"

/-- state types of the loop (in its closure): Game, WG, and the loop states CS / PS / FC / FS / CC / S -/
def isState (L : NameSet) (n : Name) : Bool := ["Game", "WG", "CS", "PS", "FC", "FS", "CC", "S"].contains (lastC n) && (`CR).isPrefixOf n && L.contains n

/-- extension-point data the loop is parameterised by (card data builds these) -/
def isBuilderTy (n : Name) : Bool := ["Rules", "RCtx", "SAct", "EffI"].contains (lastC n) && (`CR).isPrefixOf n

partial def resultHead : Expr → Name
  | .forallE _ _ b _ => resultHead b
  | .mdata _ e => resultHead e
  | e => e.getAppFn.constName?.getD .anonymous

/-- hypotheses of a ∀-telescope that equate a store reader to [] or none -/
partial def guards (env : Environment) (L : NameSet) : Expr → List String
  | .forallE _ d b _ =>
    let rest := guards env L b
    match d.eq? with
    | some (_, l, r) =>
      let isEmpty (e : Expr) : Bool := e.isAppOf ``List.nil || e.isAppOf ``Option.none
      let side := if isEmpty r then some l else if isEmpty l then some r else none
      match side with
      | some x =>
        let cs := x.getUsedConstants.filter (fun c => isStore c && (L.contains c || (`CR).isPrefixOf c))
        if cs.isEmpty then rest else (toString (cs.toList.take 3)) :: rest
      | none => rest
    | none => rest
  | .mdata _ e => guards env L e
  | _ => []
def main (args : List String) : IO Unit := do
  let [modl, namesF, out] := args | throw <| IO.userError "args: MODLIST NAMES OUT"
  initSearchPath (← findSysroot)
  let mods := (← IO.FS.lines modl).filter (· ≠ "")
  let env ← importModules (mods.map fun m => { module := m.toName }) {} (trustLevel := 1024) (loadExts := false)
  let roots := [`CR.Canon.crun, `CR.CastGate.crun, `CR.DeclGate.drun, `CR.DeclGate.declarationRun, `CR.DeclGate.canonicalDeclarationRun, `CR.DeclGate.dstepOrderedBlocks, `CR.DeclGate.dstepOrderedDamage, `CR.DeclGate.submitDamageGroup, `CR.DeclGate.submitBlockGroup, `CR.MultiR102.mrunWithRanges, `CR.GameLeaveAll.lrun, `CR.Gm.lrun, `CR.CZDeck.archenemyRun, `CR.CZDeck.planechaseRun].filter env.contains
  IO.eprintln s!"roots {roots}"
  let L := closure env roots
  let nL := L.toList.filter (isProjectDef env) |>.length
  IO.eprintln s!"closure: {L.toList.length} constants, {nL} project definitions"
  -- index theorems by their last 2..4 name components
  let mut idx : Std.HashMap String (List Name) := {}
  let mut byLast : Std.HashMap String (List Name) := {}
  for (n, ci) in env.constants.toList do
    if (`CR).isPrefixOf n then
      if let .thmInfo _ := ci then
        byLast := byLast.insert (lastK n 1) (n :: byLast.getD (lastK n 1) [])
        for k in [2, 3, 4] do
          if n.components.length > k then
            idx := idx.insert (lastK n k) (n :: (idx.getD (lastK n k) []))
  let names := (← IO.FS.lines namesF).filter (· ≠ "")
  let mut rows : Array String := #[]
  for s in names do
    let k := (s.splitOn ".").length
    let cands := idx.getD s []
    -- fallback: ledger `Mod.rest` = a theorem whose name ends with `rest`, declared in module CR.Mod
    let cands := if !cands.isEmpty then cands else
      match s.splitOn "." with
      | m :: r@(_ :: _) =>
        let rest := ".".intercalate r
        let mod := (`CR).str m
        let k := r.length
        (byLast.getD (r.getLast!) []).filter fun n =>
          lastK n k == rest && (match env.getModuleIdxFor? n with
            | some i => env.header.moduleNames[i.toNat]! == mod | none => false)
      | _ => []
    -- a bare single-component name also tried under CR.Gm / CR
    let cands := if cands.isEmpty then [(`CR.Gm ++ s.toName), (`CR ++ s.toName)].filter env.contains else cands
    let _ := k
    match cands with
    | [] => rows := rows.push s!"{s}\t-\tunknown\t\t\t"
    | n :: _ =>
      match env.find? n with
      | some ci =>
        let ty := ci.type
        let all := ty.getUsedConstants
        let cs := all.filter (isProjectDef env)
        let builder (c : Name) : Bool := match env.find? c with
          | some ci => isBuilderTy (resultHead ci.type) && L.contains (resultHead ci.type) | none => false
        let onL := cs.filter (fun c => L.contains c || builder c)
        let offL := cs.filter (fun c => !(L.contains c || builder c))
        let reader (c : Name) : Bool := builder c || (match env.find? c with
          | some ci => ci.type.getUsedConstants.any (isState L) | none => false)
        let rd := onL.filter reader
        let stateful := all.any (isState L)
        let gs := guards env L ty
        let cls := if cs.isEmpty || onL.isEmpty then "island"
          else if rd.isEmpty || !stateful then "helper"
          else if gs.isEmpty then "loop" else "guarded"
        let fmt (a : Array Name) := ",".intercalate ((a.toList.take 6).map toString)
        rows := rows.push s!"{s}\t{n}\t{cls}\t{fmt onL}\t{";".intercalate gs}\t{fmt offL}"
      | none => rows := rows.push s!"{s}\t{n}\tunknown\t\t\t"
  IO.FS.writeFile out ("\n".intercalate rows.toList ++ "\n")
  IO.eprintln s!"wrote {rows.size}"
