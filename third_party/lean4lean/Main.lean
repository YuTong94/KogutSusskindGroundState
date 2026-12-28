import Lean
import Lean4Lean.Replay

/-!
# Replay the compiled project proofs with Lean4Lean

Run with `bash tools/lean4lean.sh` after `lake build`.
The initial environment contains only external dependencies. The
project modules are read in dependency order. Each one's declarations
are checked by Lean4Lean.Replay.replay before proceeding to the next.
-/

open Lean

private def kernelBase (all : EnvironmentHeader) : IO Kernel.Environment := do
  let deps := all.moduleNames.filterMap fun name =>
    if (`KSVacuum).isPrefixOf name then none else some ({ module := name } : Import)
  return (← importModules deps {}).toKernelEnv

/-- Multiple modules can generate the same equation lemma. Check that
their statements agree and submit the repeated proof under a fresh name. -/
private def freshCopy (old new : ConstantInfo) (index : Nat) : IO ConstantInfo := do
  let (.thmInfo a, .thmInfo b) := (old, new)
    | throw <| IO.userError s!"Unexpected duplicate declaration {new.name}"
  unless a.type == b.type && a.levelParams == b.levelParams do
    throw <| IO.userError s!"Inconsistent theorem types at {new.name}"
  return .thmInfo { b with name := .num `VacuumReplay.duplicate index }

/-- Test the actual type checker and require the expected failure mode. -/
private def controls (env : Kernel.Environment) : IO Unit := do
  let test := fun (p : Name) => Lean4Lean.addDecl env (.thmDecl {
      name := `VacuumReplay.control, levelParams := [], type := mkConst p,
      value := mkConst ``True.intro }) true
  unless (test ``True).isOk do throw <| IO.userError "Valid proof rejected"
  unless (test ``False) matches .error (.declTypeMismatch ..) do
    throw <| IO.userError "Expected a proof type mismatch"
  IO.println "Lean4Lean controls passed."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let all := (← importModules #[{ module := `KSVacuum }] {}).header
  let mut env ← kernelBase all
  controls env
  let mut count := 0
  let mut theoremCount := 0
  let mut modules := 0
  let mut duplicates := 0
  let mut generated := 0
  let mut runtime := 0
  for name in all.moduleNames, md in all.moduleData do
    unless (`KSVacuum).isPrefixOf name do continue
    if name == `KSVacuum then
      unless md.constants.isEmpty do throw <| IO.userError "Expected an import-only root"
      continue
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for c in md.constants do
      if c.isUnsafe then
        runtime := runtime + 1
        continue
      if c.isPartial then
        unless c.name.toString.endsWith "._unsafe_rec" do
          throw <| IO.userError s!"Unexpected partial declaration {c.name}"
        generated := generated + 1
        continue
      if c.isAxiom then throw <| IO.userError s!"Unexpected project axiom {c.name}"
      let c ← match env.find? c.name with
        | none => pure c
        | some old => do
          duplicates := duplicates + 1
          freshCopy old c duplicates
      if constants.contains c.name then
        throw <| IO.userError s!"Duplicate within {name} at {c.name}"
      constants := constants.insert c.name c
      if c.isTheorem then theoremCount := theoremCount + 1
      count := count + 1
    env := (← Lean4Lean.Replay.replay { newConstants := constants } env).2
    for (n, _) in constants do
      unless (env.find? n).isSome do
        throw <| IO.userError s!"Missing checked declaration {n}"
    modules := modules + 1
    if modules % 100 == 0 then
      IO.println s!"Replayed {modules} modules through {name}"
      (← IO.getStdout).flush
  unless (env.find? `KSVacuum.pinN_spec).any (·.isTheorem) do
    throw <| IO.userError "Pin theorem missing from replay"
  IO.println s!"Replayed {count} declarations including {theoremCount} theorem entries in {modules} modules."
  IO.println s!"Rechecked {duplicates} repeated proofs. Excluded {generated} generated recursion helpers and {runtime} unsafe runtime entries."
