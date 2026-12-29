import KSVacuum.VarianceRootLabelledAxes
import KSVacuum.RectJetLine

/-!
# Flattening the product chart into the mixed scalar axes
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian Hessian.Coordinates Jets
open Perturbed.Variance Perturbed.Variance.Roots
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l]

def bundleParent (n m l : ℕ) [NeZero n] [NeZero m] [NeZero l] :
    (Label n m l → ℝ) →L[ℝ] (Edge n m l → Color) :=
  ContinuousLinearMap.pi fun e => ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e,i)

theorem bundleParent_apply (u : Label n m l → ℝ) (e : Edge n m l) (i : Fin 3) :
    bundleParent n m l u e i = u (e,i) := rfl

theorem bundleParent_axis (j : Label n m l) :
    bundleParent n m l (axis j) = impulse j := by
  funext e i
  by_cases a : e = j.1
  · simp [bundleParent_apply,impulse,axis_at,Prod.ext_iff,a]
  simp [bundleParent_apply,impulse,axis_at,Prod.ext_iff,a]

variable [NeZero N] [NeZero M] [NeZero T]

def mixFree : (P.MixedAxis → ℝ) →L[ℝ] (P.Scalar → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)

def mixLabels : (P.MixedAxis → ℝ) →L[ℝ] (Label n m l → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inr i)

def mixParent : (P.MixedAxis → ℝ) →L[ℝ] (Edge n m l → Color) :=
  (bundleParent n m l).comp P.mixLabels

def jointVector : (P.MixedAxis → ℝ) →L[ℝ] P.Joint :=
  P.mixParent.prod P.mixFree

theorem mixed_coords (y : P.MixedAxis → ℝ) :
    P.jointVector y = (P.mixParent y,P.mixFree y) := rfl

theorem jointVector_norm : ‖P.jointVector‖ ≤ 1 := by
  refine P.jointVector.opNorm_le_bound zero_le_one fun y => ?_
  rw [one_mul,P.mixed_coords,Prod.norm_def]
  refine max_le ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    exact norm_le_pi_norm y (.inr (e,i))
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm y (.inl i)

theorem jointVector_cost {f : P.Joint → ℝ} (h : ContDiffAt ℝ r f 0) :
    ‖iteratedFDeriv ℝ r (f ∘ P.jointVector) 0‖ ≤ ‖iteratedFDeriv ℝ r f 0‖ := by
  rw [Jets.compose_right P.jointVector (n := r) (by simpa using h),map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => P.jointVector_norm))

end KSVacuum.Haar.Forest.Rect.Mesh
