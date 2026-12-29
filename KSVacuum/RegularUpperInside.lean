import KSVacuum.RegularUpperAction
import KSVacuum.RectMarginPrices

/-!
# The product link ball lies inside the regular plaquette test at all sufficiently small spacings
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {N M T : ℕ} {b ρ : ℝ}

/-- The metric costs from the square-root link ball to the plaquette tests. -/
def linkMargin (ρ b : ℝ) :=
  threshold ρ b ≤ 2*π ∧ 4 * √b ≤ threshold ρ b / π

theorem linkMargin_small (hρ : 0 < ρ) : Weak.small (linkMargin ρ) := by
  have e : 0 < (1:ℝ)/2 - Weak.η := by unfold Weak.η; norm_num
  apply ((child_small ρ (mul_pos zero_lt_two pi_pos)).and (power_small e (4*π) hρ)).mono
  rintro b z _ ⟨l,h⟩
  refine ⟨l,(le_div_iff₀ pi_pos).mpr ?_⟩
  rw [sqrt_eq_rpow,show (1:ℝ)/2 = (1/2-Weak.η)+Weak.η by ring,rpow_add z,threshold]
  linarith only [mul_le_mul_of_nonneg_right h (rpow_pos_of_pos z Weak.η).le]

theorem linkMargin.inside (h : linkMargin ρ b) :
    linkBall N M T (√b) ⊆ {V | Round V (threshold ρ b)} := by
  intro V v
  have e := (show 0 ≤ 4 * √b by positivity).trans h.2
  have u : 0 ≤ threshold ρ b := by
    simpa only [zero_mul] using (le_div_iff₀ pi_pos).mp e
  exact (round_iff V u h.1).mpr ((linkBall_curvature (sqrt_nonneg b) v).mono
    (h.2.trans (chord_bounds u h.1).1))

theorem linkMargin.round (h : linkMargin ρ b) (V : Edge N M T → GroupQ)
    (e : ∀ i, roundDistance (reprQ (V i)) ≤ √b) : Round V (threshold ρ b) :=
  h.inside (linkBall_of_round e)

end KSVacuum.Haar.Forest.Rect.Mesh
