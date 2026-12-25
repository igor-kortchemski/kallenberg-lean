/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
import Kallenberg.All

/-!
Prints the statements of the declarations named in the file `STATEMENTS_IN`, with the definitions of
the library that they use, to the file `STATEMENTS_OUT`.

`statements.py` runs it. `raw` is the full internal form of a statement and of these definitions: the
English text of a result records its fingerprint, so that a changed statement is noticed.
-/

open Lean Meta Elab Command
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Statements

def isOwn (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i]!).getRoot == `Kallenberg
  | none => false

/-- The definitions of the library met in `e`, each one after those it uses. -/
partial def visit (e : Expr) : StateT (NameSet × Array Name) MetaM Unit := do
  for c in e.getUsedConstants do
    let env ← getEnv
    let c := match env.getProjectionFnInfo? c with
      | some i => i.ctorName.getPrefix
      | none => if (env.find? c).any (·.isCtor) then c.getPrefix else c
    if (← get).1.contains c || !isOwn env c then continue
    modify fun s => (s.1.insert c, s.2)
    let some info := env.find? c | continue
    if info matches .thmInfo _ then continue
    visit info.type
    if isStructure env c then
      visit (getStructureCtor env c).type
    else if let some v := info.value? then
      visit v
    modify fun s => (s.1, s.2.push c)

/-- A constant: how Lean prints it, its full form, and where its source is. -/
def describe (n : Name) : MetaM Json := do
  let env ← getEnv
  let some info := env.find? n | throwError "{n} not found"
  let head := (← PrettyPrinter.ppSignature n).fmt.pretty 100
  let own := isOwn env n
  let mut text := head
  let mut raw := toString info.type
  if own && !(info matches .thmInfo _) then
    if isStructure env n then
      raw := raw ++ "\n" ++ toString (getStructureCtor env n).type
    else if let some v := info.value? then
      raw := raw ++ "\n" ++ toString v
      let body ← lambdaTelescope v fun _ b => ppExpr b
      text := s!"{head} :=\n  {(body.nest 2).pretty 100}"
  let module := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i]!
  let lines := match ← findDeclarationRanges? n with
    | some r => [r.range.pos.line, r.range.endPos.line]
    | none => []
  return Json.mkObj [("name", toString n), ("theorem", info matches .thmInfo _), ("text", text),
    ("raw", raw), ("internal", n.isInternalDetail), ("module", toString (module.getD .anonymous)),
    ("lines", toJson lines)]

def record (n : Name) : MetaM Json := do
  let env ← getEnv
  let some info := env.find? n | throwError "{n} not found"
  let search : StateT (NameSet × Array Name) MetaM Unit := do
    visit info.type
    if isOwn env n && !(info matches .thmInfo _) then
      if let some v := info.value? then visit v
  let (_, _, used) ← search.run (NameSet.empty.insert n, #[])
  return Json.mkObj [("statement", ← describe n), ("definitions", Json.arr (← used.mapM describe))]

end Statements

set_option maxHeartbeats 0 in
run_cmd do
  let some input ← IO.getEnv "STATEMENTS_IN" | throwError "STATEMENTS_IN is not set"
  let some output ← IO.getEnv "STATEMENTS_OUT" | throwError "STATEMENTS_OUT is not set"
  let names := ((← IO.FS.readFile input).splitOn "\n").filter (· ≠ "")
  let all ← names.toArray.mapM fun n =>
    liftTermElabM <| withOptions (·.set `pp.proofs false) <| Statements.record n.toName
  IO.FS.writeFile output ((Json.arr all).compress ++ "\n")
