import KSVacuum.HessianSites
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Operator bounds on the free-coordinate cube with the supremum norm
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]
open Metric
variable {R : ℝ} {F : (I → ℝ) → (I → ℝ)} {x y z : I → ℝ}

omit [DecidableEq I] in
theorem row_norm (h : ∀ i, ∑ j, |H i j| ≤ M) (hm : 0 ≤ M) (x : I → ℝ) :
    ‖H *ᵥ x‖ ≤ M * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M * ‖x‖)).mpr
  intro i
  change ‖∑ j, H i j * x j‖ ≤ _
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul,Real.norm_eq_abs (H i j)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)

omit [DecidableEq I] in
theorem Grid.Rows.norm (h : G.Rows α M H) (ha : 0 ≤ α) (hm : 0 ≤ M) (x : I → ℝ) :
    ‖H *ᵥ x‖ ≤ M * ‖x‖ := by
  apply row_norm _ hm
  intro i
  exact le_trans (sum_le_sum fun j _ => le_mul_of_one_le_left
    (abs_nonneg (H i j)) (one_le_exp (mul_nonneg ha (G.nonneg i j)))) (h i)

def linear (H : Mat I) : (I → ℝ) →L[ℝ] (I → ℝ) := H.mulVecLin.toContinuousLinearMap

omit [DecidableEq I] in
theorem linear_apply (H : Mat I) (x : I → ℝ) : linear H x = H *ᵥ x := rfl

omit [DecidableEq I] in
theorem linear_norm (h : Schur H M) (hm : 0 ≤ M) : ‖linear H‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hm (row_norm h.row hm)

omit [DecidableEq I] in
theorem linear_sub (H K : Mat I) : linear H - linear K = linear (H-K) := by
  ext x i
  change (H *ᵥ x - K *ᵥ x) i = ((H-K) *ᵥ x) i
  rw [sub_mulVec]

omit [DecidableEq I] in
theorem remainder (D : (I → ℝ) → Mat I) (hl : 0 ≤ L)
    (d : ∀ x ∈ closedBall 0 R, HasFDerivWithinAt F (linear (D x)) (closedBall 0 R) x)
    (e : ∀ x ∈ closedBall 0 R, Schur (D x-H) L)
    (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R) :
    ‖F x - F y - H *ᵥ (x-y)‖ ≤ L * ‖x-y‖ := by
  let g (x : I → ℝ) := F x - linear H x
  have p (x) (h : x ∈ closedBall 0 R) :
      HasFDerivWithinAt g (linear (D x-H)) (closedBall 0 R) x := by
    rw [← linear_sub]
    exact (d x h).sub (linear H).hasFDerivAt.hasFDerivWithinAt
  have q := (convex_closedBall (0 : I → ℝ) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    p (fun u hu => linear_norm (e u hu) hl) hy hx
  rwa [mulVec_sub,sub_sub_sub_comm]

end KSVacuum.Hessian
