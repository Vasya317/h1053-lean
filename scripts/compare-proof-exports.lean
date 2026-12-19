module

import Lake.CLI.Check
import Lean.Data.Json

/-!
Compare previously generated Challenge and Solution export data for the
Lean 4.36.0 configuration. This checks statements, exact definition bodies
and allowed axioms. It does not build untrusted source or run proof kernels,
and does not replace the sandboxed `lake comparator` command.
-/

open Lean

def primitives : Array Name :=
  (#["Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
     "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft",
     "Nat.shiftRight", "String.ofList", "Char.ofNat", "List", "eagerReduce",
     "Nat", "String", "String.mk", "Char", "optParam", "autoParam", "semiOutParam",
     "outParam"] : Array String).map String.toName

public def main (args : List String) : IO Unit := do
  let (challengePath, solutionPath, configPath) ← match args with
    | [challengePath, solutionPath] => pure (challengePath, solutionPath, "comparator.json")
    | [challengePath, solutionPath, configPath] => pure (challengePath, solutionPath, configPath)
    | _ => throw <| IO.userError "expected two export paths and an optional Comparator configuration"
  let raw ← IO.FS.readFile configPath
  let cfg ← IO.ofExcept <| Json.parse raw >>= fromJson? (α := Lake.Check.Config)
  let names := cfg.theorem_names.map String.toName
  let defs := cfg.definition_names.getD #[] |>.map String.toName
  let allowed := cfg.permitted_axioms.map String.toName
  let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk challengePath .read)
  let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk solutionPath .read)
  IO.ofExcept <| Lake.Check.compareAt challenge solution (names ++ allowed) defs primitives
  IO.ofExcept <| Lake.Check.checkAxioms solution names defs allowed
  for defName in defs do
    unless challenge.constMap[defName]? == solution.constMap[defName]? do
      throw <| IO.userError s!"definition body mismatch: {defName}"
  IO.println "PASS: exact statement, exact bodies of conclusion definitions and allowed solution axioms"
