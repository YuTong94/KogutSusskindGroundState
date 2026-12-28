import KSVacuum.CubeInverseVolume

/-!
# Exact change of Lebesgue measure with the inverse Jacobian
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
open Metric intervalIntegral
variable {A : ℝ → Mat I} {R : ℝ} {x y : I → ℝ}
  {Q : (I → ℝ) → Mat I} {E : (I → ℝ) → ℝ} {F : (I → ℝ) → (I → ℝ)}
  {t : ℝ}
variable [DecidableEq I] {u : I → ℝ}
open MeasureTheory
open scoped MatrixOrder NNReal

def directCost (V α c M R L : ℝ) (k : ℕ) :=
  2*sqrtSlope V α c M k*L*R + M*rootCost V α c M k

namespace Family
variable (h : Family G α c M V k R L Q)
include h

theorem chart_lipschitz :
    LipschitzOnWith (directCost V α c M R L k).toNNReal (chart Q) (closedBall 0 R) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  have a := h.distortion hx hy
  have l := h.center.sqrt (h.symmetry _ (mem_closedBall_self h.radius)) h.geometry h.volume
  have p := l.1.norm (half_pos h.center.range.1).le
    (mul_nonneg h.center.size (h.center.rootCost_nonneg h.volume k)) (x-y)
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal (directCost V α c M R L k))
    (norm_nonneg _))
  rw [directCost,add_mul]
  linarith only [a,p,norm_sub_norm_le (chart Q x-chart Q y) (CFC.sqrt (Q 0) *ᵥ (x-y))]

theorem volume_formula (s : Small V α c M k L R) (Z : (I → ℝ) → ℝ) :
    ∫ x in closedBall 0 R, Z x =
      ∫ w in chart Q '' closedBall 0 R,
        jacobian (chart Q) (closedBall 0 R) w * Z (back (chart Q) (closedBall 0 R) w) := by
  apply inverse_substitution (K:=⟨2*rootCost V α c M k,
    mul_nonneg (by norm_num) (h.center.rootCost_nonneg h.volume k)⟩)
    (isCompact_closedBall _ _) h.chart_lipschitz.continuousOn (h.inverse s).1 _ Z
  exact (h.inverse s).2.2

theorem change_of_variables (s : Small V α c M k L R)
    (e : ∀ x ∈ closedBall 0 R, E x = E 0 + (∑ i, (chart Q x i)^2)/2)
    (Z : (I → ℝ) → ℝ) (r : ℝ) :
    ∫ x in closedBall 0 R, exp (-E x/r) * Z x =
      exp (-E 0/r) * ∫ w in chart Q '' closedBall 0 R,
        exp (-(∑ i, (w i)^2)/(2*r)) * jacobian (chart Q) (closedBall 0 R) w *
          Z (back (chart Q) (closedBall 0 R) w) := by
  rw [h.volume_formula s,← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun (isCompact_closedBall _ _ |>.image_of_continuousOn
    h.chart_lipschitz.continuousOn |>.measurableSet)
  rintro _ ⟨x,hx,rfl⟩
  dsimp only
  rw [back_eq (h.inverse s).1 hx,e x hx,show -(E 0 + (∑ i, (chart Q x i)^2)/2)/r =
    -E 0/r + -(∑ i, (chart Q x i)^2)/(2*r) by ring,exp_add]
  ring

end Family
end KSVacuum.Hessian
