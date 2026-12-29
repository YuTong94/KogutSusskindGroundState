import KSVacuum.RegularUpperSlice
import KSVacuum.MicroHeatDyadic

/-!
# The sampled and split partition functions on an arbitrary rectangle
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
open scoped ENNReal
namespace MicroSlice
variable (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] (a c : ℝ)

def Z :=
  (∫⁻ U, density (kernelLimit a c spatialPotential) U
    ∂product probability (Edge N M T)).toReal

def Z₀ :=
  (∫⁻ U, density (magneticStep a c spatialPotential) U
    ∂product probability (Edge N M T)).toReal

def pressure := log (Z N M T a c) / ((N*a) * (M*a) * (T*(c*a)))

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
