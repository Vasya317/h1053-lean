module

import Lake.CLI.Check
import Lean.Data.Json

/-!
Compare the values and dependencies of the configured definitions in two
existing export streams. The theorem targets are compared by type and the
Solution proof is traversed to check its permitted axioms.
-/

open Lean

private def compareClosed (challenge solution : LeanExport.ExportedEnv)
    (theorems definitions allowed : Array Name) : Except String Unit := do
  for name in definitions do
    let some (.defnInfo _) := challenge.constMap[name]?
      | throw s!"Configured Challenge declaration is not a definition: {name}"
  Lake.Check.compareAt challenge solution (theorems ++ allowed) #[] definitions
  Lake.Check.checkAxioms solution theorems definitions allowed

private def fixtureVisible := Name.mkSimple "fixtureVisible"
private def fixtureSupport := Name.mkSimple "fixtureSupport"

private def closureFixture (select : Nat) : LeanExport.ExportedEnv :=
  let prop := Expr.sort .zero
  let binaryType := Expr.forallE .anonymous prop (.forallE .anonymous prop prop .default) .default
  let operation := Expr.lam .anonymous prop (.lam .anonymous prop (.bvar select) .default) .default
  let definition (name : Name) (body : Expr) : ConstantInfo :=
    .defnInfo {
      name := name
      levelParams := []
      type := binaryType
      value := body
      hints := .abbrev
      safety := .safe
      all := [name]
    }
  let declarations := ({} : Std.HashMap Name ConstantInfo)
    |>.insert fixtureSupport (definition fixtureSupport operation)
    |>.insert fixtureVisible (definition fixtureVisible (.const fixtureSupport []))
  { constMap := declarations, constOrder := #[fixtureSupport, fixtureVisible] }

private def verifyControl : IO Unit := do
  let before := closureFixture 0
  let after := closureFixture 1
  let defs := #[fixtureVisible]
  IO.ofExcept <| compareClosed before before #[] defs #[]
  IO.ofExcept <| Lake.Check.compareAt before after #[] defs #[]
  match compareClosed before after #[] defs #[] with
  | .error message =>
    unless message == "Const does not match between challenge and target 'fixtureSupport'" do
      throw (IO.userError message)
  | .ok _ => throw (IO.userError "The altered supporting definition was accepted")
  IO.println "PASS: same definition, altered supporting value rejected"

public def main (args : List String) : IO Unit := do
  match args with
  | ["--self-test"] => verifyControl
  | [challengePath, solutionPath, configPath] =>
    let raw ← IO.FS.readFile configPath
    let cfg ← IO.ofExcept <| Json.parse raw >>= fromJson? (α := Lake.Check.Config)
    let theorems := cfg.theorem_names.map String.toName
    let definitions := (cfg.definition_names.getD #[]).map String.toName
    let allowed := cfg.permitted_axioms.map String.toName
    if theorems.isEmpty || definitions.isEmpty then
      throw (IO.userError "Expected named theorem and definition targets")
    let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk challengePath .read)
    let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk solutionPath .read)
    IO.ofExcept <| compareClosed challenge solution theorems definitions allowed
    IO.println s!"PASS: {theorems.size} theorem types and {definitions.size} definition dependency closures"
  | _ => throw (IO.userError "Expected --self-test or two exports and a Comparator configuration")
