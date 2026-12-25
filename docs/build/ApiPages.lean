/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
import DocGen4

/-!
Writes the doc-gen4 pages of the given modules, and of no other module.

doc-gen4's own Lake target documents every imported module, Mathlib's included. This program loads the
modules once and writes only their pages. Declarations of Mathlib and of Lean are still linked, to
pages that do not exist here; `make_site.py` sends these links to the public Mathlib documentation.
-/

open Lean DocGen4 DocGen4.DB DocGen4.Output

/-- The source page of a module, with the lines of the declaration. -/
def sourceLink (base : String) (module : Name) : Option DeclarationRange → String :=
  let path := "/".intercalate (module.components.map (Name.toString (escape := false)))
  SourceLinker.mkGithubSourceLinker s!"{base}/{path}.lean"

/-- `apipages BUILD_DIR SOURCE_URL MODULE...` writes the pages in `BUILD_DIR/doc`. -/
def main (args : List String) : IO UInt32 := do
  let build :: source :: modules := args
    | IO.eprintln "usage: apipages BUILD_DIR SOURCE_URL MODULE..."; return 1
  if modules.isEmpty then
    IO.eprintln "no module given"; return 1
  let buildDir : System.FilePath := build
  let targets := (modules.map String.toName).toArray
  let result ← load <| .analyzeConcreteModules targets
  disableBibFile buildDir
  updateModuleDb builtinDocstringValues result buildDir "api-docs.db" (some source)
  let links : LinkingContext :=
    { moduleNames := result.moduleNames, name2ModIdx := result.name2ModIdx, sourceUrls := {} }
  let config ← getSimpleBaseContext buildDir (Hierarchy.fromArray targets)
  let (pages, json) ← htmlOutputResultsParallel config (buildDir / "api-docs.db") links targets
    (sourceLinker? := some fun _ module => sourceLink source module)
  htmlOutputIndex config json #[]
  updateNavbarFromDisk buildDir
  IO.println s!"{pages.size} pages"
  return 0
