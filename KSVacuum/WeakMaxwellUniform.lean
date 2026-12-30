import KSVacuum.WeakMaxwellStep
import KSVacuum.RootedJetResponse

/-!
# A uniform supremum bound for the actual stationary linear lift
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c γ J K B β : ℝ} {D : Responses g f c}
variable (P : Mesh k N M T n m l)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
open Atlas Linearized Mesh TreeChart.Series Hessian
variable {α A : ℝ} (w : Window k)
  (p : 0 < α) (lγ : 0 < γ) (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
  (size : FitsWindow n m l (depthAt w α A γ J B)) (z : 0 ≤ A)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem colour_field_norm (F : Edge n m l → ℍ) :
    ‖colourField F‖ ≤ 2 * ‖F‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  exact (colour_bound _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm F e) (by norm_num))

attribute [local irreducible] freeRadius curvatureLimit chartRadius stationaryRate

include p lγ q₁ q₂ grid hc cells bB size z
theorem uniform_lift (F : Edge n m l → ℍ) :
    ‖P.responseLift w α A γ J B D (colourField F)‖ ≤
      2 * |stationaryRate w α A γ J B 1| * ‖F‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => ?_
  have d := (P.stationary_fields 1 w (absent_admissible α z) p lγ absent_symmetric
    (σ := 0) (by norm_num) q₁ q₂ grid hc cells bB (Mesh.trivial n m l) size
    (half_pos (curvatureLimit_pos bB w α A γ J)).le (X₀ := 0)
    (by rw [norm_zero]; exact (chartRadius_pos bB w α A γ J).le) e 1).bound 1 le_rfl
  rw [norm_iteratedFDeriv_one,one_mul,pow_one] at d
  refine ((fderiv ℝ (P.liftLink w α A γ J B D 0 0 1 e) 0).le_opNorm
    (colourField F)).trans ?_
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul (d.trans (le_abs_self _)) (colour_field_norm F) (norm_nonneg _) (abs_nonneg _)

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
