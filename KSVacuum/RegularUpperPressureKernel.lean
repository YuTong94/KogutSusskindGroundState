import KSVacuum.RegularUpperPressureUniform
import KSVacuum.RegularUpperLimit

/-!
# Uniform-history pressure for the continuous heat kernel
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

open Physical.PW.Micro MicroSlice

namespace GridLevel
variable (U : GridLevel X Y c B β)

def kernelDensity (ξ : ℝ) : U.Links → ℝ≥0∞ :=
  MicroSlice.density (kernelLimit ξ c spatialPotential)

def kernelMass (ξ : ℝ) := (U.partition (U.kernelDensity ξ)).toReal

theorem kernelMass_pos {ξ : ℝ} (ha : 0 < ξ) (hc : 0 < c) (small : 36*(ξ*c) ≤ 1) :
    0 < U.kernelMass ξ :=
  ENNReal.toReal_pos (U.kernel_partition_pos ha hc small).ne'
    (density_finite (controlled_kernel ha hc small) ha hc)

end GridLevel

namespace GridRun
variable (t : GridRun X Y c B β n)

/-- All hypotheses concern this single torus, with no prior pressure or
unequal-grid estimate. The scalar R is per microscopic lattice site. -/
structure UniformInputs (W : Finset (Σ k : ℕ, Window k)) (α A ρ H R : ℝ)
    (G : Entries) (z : ℕ → ℝ) : Prop where
  moments : t.WithMoments G α A ρ z
  windows : t.Uses W
  step : 36*(z 0*c) ≤ 1
  cost : 0 ≤ H
  threshold : 0 < ρ
  expansion : (t.level 0).InitialEstimate ρ (z 0) G (R * (t.level 0).sites) H
    ((t.level 0).kernelDensity (z 0))
  reflection : ∃ (r : ℕ) (L V₀ : ℝ), ∃ J P D,
    200 ≤ r ∧ (t.level n).sites * z n ^ 3 ≤ V₀ ∧
    baseScalar (z 0) c * (t.level 0).sites - R * (t.level 0).sites ≤
      L * (t.level 0).sites * log (2 / z 0) ∧
    UniformCut W r α A B β ρ c H L V₀ (z n) ∧
    t.ReflectedFailures ((t.level 0).law ((t.level 0).kernelDensity (z 0))) z ρ r J P D

variable {t} (u : t.UniformInputs W α A ρ H R G z)
include u

theorem UniformInputs.partition :
    |log ((t.level 0).kernelMass (z 0)) - t.leadingScalar α A G z (R * (t.level 0).sites)| ≤
      pressureBudget W α A B β ρ H * (t.level n).sites * log (2/z n) := by
  obtain ⟨r,L,V₀,J,P,D,g,v,o,e,s⟩ := u.reflection
  have q := t.trace_data u.moments.nonempty (Nat.zero_le n)
  have p := u.moments.initial
  exact u.moments.uniform_partition (controlled_kernel p q.aspect u.step)
    (spatial_continuous p q.aspect u.step).measurable u.cost u.expansion o u.windows
    u.threshold q.rate.positive g v e s

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
