import KSVacuum.LocalJetChart

/-!
# Differentiating the selected inverse on the entire interior image
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {i j : I} (p : 0 < α) {F : (I → ℝ) → I → ℝ}
  (geo : G.Growth V s) (hV : 0 ≤ V)
open Matrix
variable {R L : ℝ}
namespace ChartTest
variable (h : ChartTest G α B L R V s n F) (a : x ∈ ball 0 R)
include h a

theorem back_smooth : ContDiffAt ℝ ∞ (back F (closedBall 0 R)) (F x) :=
  (smooth_back (closedBall_mem_nhds_of_mem a) h.injective h.lower
    (h.forward x a).smooth (by simp)).1

variable [DecidableEq I]

theorem back_derivative :
    fderiv ℝ (back F (closedBall 0 R)) (F x) = linear (jacD F x)⁻¹ := by
  obtain ⟨_,_,T,d,e⟩ := smooth_back (closedBall_mem_nhds_of_mem a) h.injective h.lower
    (h.forward x a).smooth (by simp)
  rw [e,← (linear_inverse (isUnit_iff_ne_zero.mpr (h.nonsingular a))).2,
    jacD_linear,d,ContinuousLinearMap.inverse_equiv]

theorem back_coordinate (i j : I) :
    grad j (fun y => back F (closedBall 0 R) y i) (F x) = (jacD F x)⁻¹ i j := by
  rw [← jacD_entry ((h.back_smooth a).differentiableAt (by simp)),jacD_axis,
    h.back_derivative a,linear_apply,unit_action]

theorem back_germ (i j : I) :
    grad j (fun y => back F (closedBall 0 R) y i) =ᶠ[𝓝 (F x)]
      (fun z => (jacD F z)⁻¹ i j) ∘ back F (closedBall 0 R) := by
  have t := smooth_back (closedBall_mem_nhds_of_mem a) h.injective h.lower
    (h.forward x a).smooth (by simp)
  have e := t.1.continuousAt.eventually (isOpen_ball.eventually_mem
    (show back F (closedBall 0 R) (F x) ∈ ball 0 R by
      rw [back_eq h.injective (ball_subset_closedBall a)]
      exact a))
  filter_upwards [t.2.1,e] with y hy hy'
  obtain ⟨z,hz,rfl⟩ := hy
  rw [back_eq h.injective hz] at hy'
  rw [Function.comp_apply,back_eq h.injective hz]
  exact h.back_coordinate hy' i j

end ChartTest

end KSVacuum.Hessian.Coordinates
