import Lake.CLI.Check
import Lean.Data.Json

open Lean

def main (args : List String) : IO Unit := do
  let [challengePath, solutionPrefixPath, configPath] := args
    | throw (IO.userError "Expected a Challenge export, its exact Solution prefix, and the Comparator configuration")
  let raw ← IO.FS.readFile configPath
  let cfg ← IO.ofExcept <| Json.parse raw >>= fromJson? (α := Lake.Check.Config)
  let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk challengePath .read)
  let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk solutionPrefixPath .read)
  let allowed := cfg.permitted_axioms.map String.toName
  let definitions := (cfg.definition_names.getD #[]).map String.toName
  let theorems := cfg.theorem_names.map String.toName
  if definitions.isEmpty || theorems.isEmpty then
    throw (IO.userError "Expected theorem and definition targets")
  let mut roots := definitions
  for name in theorems do
    let some (.thmInfo info) := challenge.constMap[name]?
      | throw (IO.userError s!"Challenge theorem absent: {name}")
    roots := roots ++ info.type.getUsedConstants
  for name in definitions do
    let some (.defnInfo _) := challenge.constMap[name]?
      | throw (IO.userError s!"Configured definition absent in Challenge: {name}")
  IO.ofExcept <| Lake.Check.compareAt challenge solution allowed #[] roots
  IO.println s!"PASS: exact V55 transitive definition and theorem-type dependency closure ({definitions.size} definitions)"
