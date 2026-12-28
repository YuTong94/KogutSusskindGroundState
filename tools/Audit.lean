import Lean
import KSVacuum

/-! Inspect axiom dependencies of every local logical declaration. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut proofs : Nat := 0
  let mut count : Nat := 0
  let mut used : NameSet := {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in env.header.moduleNames, md in env.header.moduleData do
    unless (`KSVacuum).isPrefixOf name && name != `KSVacuum do continue
    modules := modules + 1
    for c in md.constants do
      if c.isUnsafe || c.isPartial then continue
      if c.isAxiom then throwError "local axiom {c.name}"
      count := count + 1
      if c.isTheorem then proofs := proofs + 1
      for a in ← collectAxioms c.name do
        unless allowed.contains a do throwError "{c.name} depends on {a}"
        used := used.insert a
  unless proofs > 0 do throwError "no project proofs"
  for n in ← IO.FS.lines "tools/cross-check/roots.txt" do
    unless (env.find? n.toName).any (·.isTheorem) do throwError "missing theorem {n}"
  logInfo m!"Audited {count} logical declarations, {proofs} theorem entries, {modules} modules. Axioms {used.toArray}."
