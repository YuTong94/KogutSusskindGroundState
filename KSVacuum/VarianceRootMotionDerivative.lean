import KSVacuum.VarianceRootMotion
import KSVacuum.VarianceRootSpatialNorm
import KSVacuum.VarianceRootSpectral

/-!
# From changing values to rows of the free differential
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} {G : Hessian.Grid I} {i j k a : I}
  {α β γ η B C D M L V R : ℝ} {S d n : ℕ}
  {x y z : I → ℝ} {f g : (I → ℝ) → ℝ}
  {H K P Q : Mat I}
  (p : 0 < α) (q : 0 < β) (l : α ≤ β)
variable [Fintype I] (geo : G.Growth V d) (v : 0 ≤ V)
variable [DecidableEq I] {c : ℝ} {U W : (I → ℝ) → Mat I}
  (h : Family G γ c M V d R L U) (w : Family G γ c M V d R L W)
  (s : Small V γ c M d L R) (r : 0 < R)


theorem direction_at {F : (I → ℝ) → I → ℝ} (h : DifferentiableAt ℝ F x)
    (i : I) (z : I → ℝ) :
    (jacD F x *ᵥ z) i = fderiv ℝ (fun u => F u i) x z := by
  let T : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have d : HasFDerivAt (fun u => F u i) (T.comp (fderiv ℝ F x)) x :=
    T.hasFDerivAt.comp x h.hasFDerivAt
  rw [d.fderiv,← linear_apply,jacD_linear]
  rfl

include p q geo v r in
theorem jacobian_motion {F Y : (I → ℝ) → I → ℝ} (b : 0 ≤ B) (c : 0 ≤ C)
    (u : ∀ y ∈ closedBall 0 R, VectorTest G β 2 B y F)
    (w : ∀ y ∈ closedBall 0 R, VectorTest G β 2 B y Y)
    (j : ∀ y ∈ closedBall 0 R, ∀ i, |F y i - Y y i| ≤ C * depthWeight G α a S i)
    (hx : x ∈ closedBall 0 (R/2)) :
    RowMotion G (α/2) a S (firstLoss V β B C R d) (jacD F x) (jacD Y x) := by
  have t := factor_nonneg q v d 2
  have z : x ∈ closedBall 0 R := closedBall_subset_closedBall (half_le_self r.le) hx
  refine ⟨nextCost_nonneg c (mul_nonneg (mul_nonneg zero_le_two b) t) r,fun y i => ?_⟩
  have l := gradient_difference q p geo v r c b
    (f := fun z => F z i) (g := fun z => Y z i)
    (fun _ hz => u _ hz i) (fun _ hz => w _ hz i) (fun _ hz => j _ hz i) hx
  rw [direction_at ((u _ z).smooth.differentiableAt (by simp)),
    direction_at ((w _ z).smooth.differentiableAt (by simp)),← Real.norm_eq_abs,mul_right_comm]
  change ‖(fderiv ℝ (fun z => F z i) x - fderiv ℝ (fun z => Y z i) x) y‖ ≤ _
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))

end KSVacuum.Perturbed.Variance.Roots
