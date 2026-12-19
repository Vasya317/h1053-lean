import Lean

open Lean

private def declarations (base : String) : IO (Array ConstantInfo) := do
  let object := System.FilePath.mk base
  let parts ← readModuleDataParts #[object, object.addExtension "server", object.addExtension "private"]
  let some (data, _) := parts[2]? | throw <| IO.userError "Missing private object data"
  return data.constants

def main (args : List String) : IO Unit := do
  let original :: rebuilt :: targets := args | throw <| IO.userError "Expected two object paths and declared names"
  unless targets.length == 3 do throw <| IO.userError "Expected the original definition and two theorems"
  let old ← declarations original
  let new ← declarations rebuilt
  for target in targets do
    let name := target.toName
    let some before := old.find? (·.name == name) | throw <| IO.userError s!"Unknown original declaration: {name}"
    let some after := new.find? (·.name == name) | throw <| IO.userError s!"Unknown rebuilt declaration: {name}"
    unless before.levelParams == after.levelParams && before.type == after.type do
      throw <| IO.userError s!"Declaration type changed: {name}"
    match before, after with
    | .defnInfo a, .defnInfo b =>
      unless a.value == b.value do throw <| IO.userError s!"Definition body changed: {name}"
    | .thmInfo _, .thmInfo _ => pure ()
    | _, _ => throw <| IO.userError s!"Declaration kind changed: {name}"
    IO.println s!"PASS: exact archived type for {name}"
