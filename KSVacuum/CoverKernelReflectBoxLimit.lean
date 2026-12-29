import KSVacuum.CoverKernelReflectMerge
import KSVacuum.MicroHeatLimitBounds

/-!
# Setwise convergence for the sampled magnetic measures
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

open Quadrature.Hopf
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {K : Layer N M → Layer N M → ℝ} {E : Set (Edge N M T → GroupQ)} (b : MeasurableSet E)

include b in
theorem box_real (c : Continuous (uncurry K)) (p : ∀ A B, 0 ≤ K A B) :
    (boxMeasure T K).real E =
      ∫ U in E, torus K U ∂product probability (Edge N M T) := by
  rw [measureReal_def,boxMeasure,withDensity_apply _ b,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (torus_nonneg p))
      (torus_continuous c).aestronglyMeasurable]
  simp_rw [torus_density p]

variable {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (h : 36*(a*s) ≤ 1)
include ha hs h

theorem torus_dyadic (U : Edge N M T → GroupQ) :
    Tendsto (fun n => torus (dyadicKernel a spatialPotential n s) U)
      atTop (𝓝 (torus (kernelLimit a s spatialPotential) U)) :=
  tendsto_finsetProd univ (fun i _ => (spatial_limit ha hs h).tendsto_at (plane U i,back U i))

include b in
theorem box_limit :
    Tendsto (fun n => (boxMeasure T (dyadicKernel a spatialPotential n s)).real E)
      atTop (𝓝 ((boxMeasure T (kernelLimit a s spatialPotential)).real E)) := by
  have u : a*s ≤ 1 := by linarith only [h]
  have c (n : ℕ) := dyadic_continuous (I := SpatialEdge N M) ha hs spatialPotential_continuous n
  have r (n : ℕ) (A B : Layer N M) := dyadic_range ha hs spatialPotential_continuous
    (fun Z => (spatialPotential_range Z).1) u n A B
  have e (n : ℕ) := box_real b (c n) (fun A B => (r n A B).1)
  simp_rw [e,box_real b (spatial_continuous ha hs h)
    (fun A B => (spatial_positive ha hs h A B).le)]
  refine tendsto_integral_of_dominated_convergence (torus (freeDensity (a*s)))
    (fun n => (torus_continuous (c n)).aestronglyMeasurable)
    (int_compact (torus_continuous (free_continuous (mul_pos ha hs)))) ?_
    (Eventually.of_forall (torus_dyadic ha hs h))
  intro n
  filter_upwards with U
  rw [Real.norm_of_nonneg (torus_nonneg (fun A B => (r n A B).1) U)]
  exact prod_le_prod₀ (fun _ _ => (r n _ _).1) (fun _ _ => (r n _ _).2)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
