import KSVacuum.RegularUpperPressureKernel
import KSVacuum.CoverKernelRunActual

/-!
# The equal-grid reflection estimate used to bracket pressure
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RunPlan
variable {c B β : ℝ}

/-- Reflection positivity and the geometrically supported failed-tile
events supply the single missing probability estimate in UniformInputs. -/
def Reflects (m : ℕ) (hc : 0 < c) (sf : scale c ≤ B)
    (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B) : Prop :=
  ∀ {N q l j : ℕ} [NeZero N] (a : RunPlan N q l m m j),
    N = q*m^j*m → 32 ∣ q → 32 ∣ l → ∀ {z ρ : ℝ}, 0 < z → 0 < ρ → 36*(z*c) ≤ 1 →
    ∀ r : ℕ, 200 ≤ r →
    let t := a.run hc sf r₀ small
    ∃ J P D, t.ReflectedFailures ((t.level 0).law ((t.level 0).kernelDensity z))
      (spacing m m z) ρ r J P D

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
