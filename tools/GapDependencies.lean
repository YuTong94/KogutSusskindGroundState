import Lean
import KSVacuum

/-!
# Which parts of the proof does a gap theorem use?

After building the library, run `lake env lean tools/GapDependencies.lean`.
Follow constants in types and values, including opaque proof terms. Count
each local declaration once, including the root. A module import alone
does not count as a dependency. The library-wide axiom check is separate.
-/

open Lean

run_cmd do
  let env ← getEnv
  let roots := [
    `KSVacuum.Physical.FixedBox.theorem_one,
    `KSVacuum.Physical.FixedBox.theorem_one_infima,
    `KSVacuum.Physical.FixedBox.theorem_one_operator,
    `KSVacuum.Physical.FixedBox.Fundamental.matrix_theorem_one,
    `KSVacuum.Physical.eventual_floor,
    `KSVacuum.Physical.UniformGap.theorem_one]
  let checkpoints := [
    `KSVacuum.Physical.gaussian_layers,
    `KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun.actual_pair,
    `KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun.integral_law,
    `KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep.actual_winding,
    `KSVacuum.Weak.Gaussian.Micro.microscopic_action,
    `KSVacuum.Physical.small_count,
    `KSVacuum.Physical.FixedBox.Resolution.graph_iff,
    `KSVacuum.Physical.FixedBox.Casimir.coefficient_equation,
    `KSVacuum.Physical.FixedBox.Casimir.operator_moment,
    `KSVacuum.Physical.FixedBox.Casimir.form_domain,
    `KSVacuum.Physical.FixedBox.Casimir.graph_limit,
    `KSVacuum.Physical.FixedBox.Resolution.spectral_distance,
    `KSVacuum.Physical.FixedBox.Spatial.action_ae,
    `KSVacuum.Physical.FixedBox.Spatial.tent_average,
    `KSVacuum.Physical.FixedBox.Casimir.spin_energy,
    `KSVacuum.Physical.EnergyBasis.compact_resolvent,
    `KSVacuum.Physical.FixedBox.Fundamental.matrixEnergy_eq]
  for root in roots do
    unless (env.find? root).any (·.isTheorem) do throwError "Missing theorem {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    let mut modules : NameSet := {}
    let mut proofs : Nat := 0
    while let n :: rest := todo do
      todo := rest
      if seen.contains n then continue
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx.toNat]!
      unless (`KSVacuum).isPrefixOf mod do continue
      let some c := env.find? n | throwError "No declaration for {n}"
      seen := seen.insert n
      modules := modules.insert mod
      if c.isTheorem then proofs := proofs + 1
      todo := c.type.getUsedConstants.toList ++ todo
      if let some value := c.value? (allowOpaque := true) then
        todo := value.getUsedConstants.toList ++ todo
    logInfo m!"{root} reaches {seen.toArray.size} local declarations, {proofs} theorem entries, {modules.toArray.size} modules."
    for n in checkpoints do
      unless (env.find? n).isSome do throwError "Missing checkpoint {n}"
      if seen.contains n then logInfo m!"  uses {n}"
