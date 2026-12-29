import KSVacuum.RegularUpperSkeleton
import KSVacuum.RegularUpperMicroscopic
import KSVacuum.MicroHeatWalkLimit
import KSVacuum.MicroHeatLimitBounds

/-!
# Unconditional Wilson control and normalization of the dyadic continuous kernel
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro TreeChart.RegularAction
open scoped ENNReal
namespace MicroSlice
variable {N M T : ℕ} {a c θ : ℝ}
  (U : Edge N M T → GroupQ) (t : ZMod T) (x : SpatialSite N M) (i : Axis)

variable [NeZero N] [NeZero M] [NeZero T]
  (ha : 0 < a) (hc : 0 < c) (small : 36*(a*c) ≤ 1)
include ha hc small

omit [NeZero T] in
theorem controlled_kernel :
    Controlled (N := N) (M := M) a c (kernelLimit a c spatialPotential) :=
  controlled_limit ha hc small (m := fun i : ℕ => 2^i-1) (walk_converges ha hc small)

theorem limit_borel :
    Measurable (density (T := T) (kernelLimit a c (@spatialPotential N M _ _))) :=
  density_measurable (spatial_continuous ha hc small).measurable

theorem limit_positive :
    0 < density (kernelLimit a c spatialPotential) U := by
  rw [density,pos_iff_ne_zero,Finset.prod_ne_zero_iff]
  exact fun _ _ => (ENNReal.ofReal_pos.mpr (spatial_positive ha hc small _ _)).ne'

theorem limit_upper :
    density (kernelLimit a c spatialPotential) U ≤
      historyExp (upperScalar a c * Fintype.card (Vert N M T) - exponent c * wilson U / a) :=
  (controlled_kernel ha hc small).density_upper U ha hc

end MicroSlice

open MicroSlice
namespace GridLevel
variable {X Y : ℕ} [NeZero X] [NeZero Y] {a c B β : ℝ} (U : GridLevel X Y c B β)
  (ha : 0 < a) (hc : 0 < c) (small : 36*(a*c) ≤ 1)
include ha hc small

theorem kernel_partition_pos :
    0 < U.partition (MicroSlice.density (kernelLimit a c spatialPotential)) := by
  rw [partition,lintegral_pos_iff_support (limit_borel ha hc small),
    Function.support_eq_univ (fun x => (limit_positive x ha hc small).ne'),measure_univ]
  exact zero_lt_one

theorem kernel_probability :
    IsProbabilityMeasure (U.law (MicroSlice.density (kernelLimit a c spatialPotential))) :=
  law_probability (U.kernel_partition_pos ha hc small)
    (density_finite (controlled_kernel ha hc small) ha hc)

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
