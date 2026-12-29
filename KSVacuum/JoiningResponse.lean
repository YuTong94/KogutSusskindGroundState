import KSVacuum.JoiningFTC

/-!
# Exponential insensitivity and uniform stability by inversion of the joining Hessian
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian

open Cube.Matrix Matrix Metric intervalIntegral
variable {I : Type} [Fintype I]
variable {α c M V L R η B U D : ℝ} {k : ℕ} {G : Grid I} {u v : I → ℝ}
  {Q : (I → ℝ) → Mat I} {F : (I → ℝ) → (I → ℝ)}
  {H : Mat I} {A : ℝ → Mat I}

theorem Grid.Rows.response (q : G.Rows η B H) (i : I) (x : I → ℝ) (d : 0 ≤ D)
    (p : ∀ j, |x j| ≤ D * exp (η * G.d i j)) : |(H *ᵥ x) i| ≤ D * B := by
  change |∑ j, H i j * x j| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (q i) d))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,mul_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (p j) (abs_nonneg _)

namespace Family
variable [DecidableEq I]
variable (h : Family G α c M V k R L Q) (a : u ∈ closedBall 0 R) (b : v ∈ closedBall 0 R)
  (d : ∀ x ∈ closedBall 0 R, HasFDerivAt F (linear (Q x)) x)
include h a b d

theorem response (i : I) (dh : η ≤ decay α c M/2) (z : 0 ≤ D)
    (p : ∀ j, |F u j - F v j| ≤ D * exp (η * G.d i j)) :
    |u i - v i| ≤ D * sensitivity α c M V k := by
  have w := ((h.mean_localized a b).stationary h.geometry h.volume).lower dh
  change |(u-v) i| ≤ _
  rw [h.segment_inverse a b d]
  exact w.1.response i _ z p

theorem inverse_norm : ‖u-v‖ ≤ sensitivity α c M V k * ‖F u - F v‖ := by
  have w := h.mean_localized a b
  rw [h.segment_inverse a b d]
  exact (w.stationary h.geometry h.volume).1.norm (half_pos w.range.1).le
    (mul_nonneg (div_nonneg (by norm_num) w.gap.le) (price_nonneg h.volume w.range.1 _)) _

end Family

end KSVacuum.Hessian
