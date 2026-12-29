import KSVacuum.VarianceRootMatrixCost

/-!
# Dimension free bounds for the free Hessian of a parameterized potential
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}
variable {I : Type} [Fintype I] {x : I → ℝ} {T : E → (I → ℝ) → ℝ}


theorem Costed.precompose {U : E → F →L[ℝ] H} (a : Costed K z U)
    (T : Y →L[ℝ] F) (l : ‖T‖ ≤ 1) : Costed K z (fun y => (U y).comp T) := by
  apply a.post ((ContinuousLinearMap.compL ℝ Y F H).flip T)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact (ContinuousLinearMap.opNorm_comp_le v T).trans
    (mul_le_of_le_one_right (norm_nonneg _) l)

theorem Costed.right_derivative {U : E → F → H} {w : F}
    (a : Costed K (z,w) U.uncurry) :
    Costed (fun n => K (n+1)) (z,w) (fun y => fderiv ℝ (U y.1) y.2) := by
  apply (a.derivative.precompose (ContinuousLinearMap.inr ℝ E F)
    (ContinuousLinearMap.norm_inr_le_one ..)).replace
  have d : ContDiffAt ℝ 1 U.uncurry (z,w) := a.smooth.of_le (by simp)
  filter_upwards [d.eventually (by simp)] with y hy
  have h := HasFDerivAt.comp (𝕜 := ℝ) (g := U.uncurry) (f := fun p => (y.1,p)) y.2
    (hy.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right y.1 y.2)
  exact h.fderiv

theorem cost_joint_force (a : ∀ r, ForceCost r T.uncurry (z,x) (K r)) :
    Costed K (z,x) (jointForce T) := by
  refine ⟨contDiffAt_infty.mpr ?_,fun r => (a r).joint⟩
  intro r
  have s := (a r).smooth
  push_cast at s
  exact joint_force_smooth s

theorem cost_joint_matrix (a : ∀ r, ForceCost r T.uncurry (z,x) (K r)) :
    Costed (fun n => K (n+1)) (z,x) (fun y => linear (matrix (T y.1) y.2)) := by
  have b := cost_joint_force a
  apply (b.derivative.precompose (ContinuousLinearMap.inr ℝ E (I → ℝ))
    (ContinuousLinearMap.norm_inr_le_one ..)).replace
  have d : ContDiffAt ℝ 1 (jointForce T) (z,x) := b.smooth.of_le (by simp)
  have u : ContDiffAt ℝ 2 T.uncurry (z,x) := (a 1).smooth.of_le (by norm_num)
  filter_upwards [d.eventually (by simp),u.eventually (by simp)] with y hy uy
  have w : ContDiffAt ℝ 2 (T y.1) y.2 :=
    uy.comp (f := fun v => (y.1,v)) y.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact (free_partial w (hy.differentiableAt (by simp))).symm

end KSVacuum.Perturbed.Variance.Roots
