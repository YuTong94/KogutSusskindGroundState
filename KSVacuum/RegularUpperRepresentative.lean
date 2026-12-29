import KSVacuum.RegularUpperPair
import KSVacuum.RegularUpperNormalize

/-!
# Independence of the normalized field law from the kernel representative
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
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

variable {L H R θ D γ J K : ℝ}

open Physical.PW.Micro MicroSlice

namespace GridLevel
variable {φ ψ : U.Links → ℝ≥0∞}

theorem partition_congr (h : φ =ᵐ[U.haar] ψ) : U.partition φ = U.partition ψ :=
  lintegral_congr_ae h

theorem law_congr (h : φ =ᵐ[U.haar] ψ) : U.law φ = U.law ψ := by
  rw [law,law,partition_congr h,withDensity_congr_ae h]

variable (U : GridLevel X Y c B β)
  {κ ξ : (SpatialEdge U.N U.M → GroupQ) → (SpatialEdge U.N U.M → GroupQ) → ℝ}
  (d : 2 ≤ U.T)
  (h : Function.uncurry κ =ᵐ[(planeLaw U.N U.M).prod (planeLaw U.N U.M)]
    Function.uncurry ξ)
include d h

theorem density_mass_congr : U.partition (MicroSlice.density κ) = U.partition (MicroSlice.density ξ) :=
  partition_congr (density_congr_ae d h)

theorem density_law_congr : U.law (MicroSlice.density κ) = U.law (MicroSlice.density ξ) :=
  law_congr (density_congr_ae d h)

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
