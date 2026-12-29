import KSVacuum.WordAction
import KSVacuum.RectMarginRates

/-!
# Fixed angular cutoff and length moment constants for terminal words
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak Mesh

def lengthPrice (γ : ℝ) := (8*(1+3/|γ|))^3

def wordPrice (β B : ℝ) := 3 * (lengthPrice (rateOf β) * |matrixPrice B β|)

theorem lengthPrice_nonneg (γ : ℝ) : 0 ≤ lengthPrice γ := by
  unfold lengthPrice
  positivity

theorem wordPrice_nonneg (β B : ℝ) : 0 ≤ wordPrice β B := by
  unfold wordPrice lengthPrice
  positivity

/-- Twice the smooth quaternion logarithm is the cutoff in angular units. -/
def clipped (u : List ℍ) := (2:ℝ) • Atlas.logQ (word u)

theorem clipped_agrees :
    ∃ r : ℝ, 0 < r ∧ ∀ (u : List ℍ), skew u → ∀ d : ℝ, (∀ q ∈ u, ‖q‖ ≤ d) →
      u.length*d < r → clipped u = angularLog (word u) := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp Atlas.logQ_exp
  refine ⟨r/Real.pi,by positivity,fun u hu d hd s => ?_⟩
  have p := (lt_div_iff₀' pi_pos).mp s
  have t := ((word_log hu hd).1.trans_lt p)
  have q := h (y := (1/2:ℝ) • angularLog (word u)) (by
    rw [dist_zero_right,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith)
  rw [(angularLog_spec (word_unit hu)).2.2] at q
  rw [clipped,q,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]

theorem clipped_bounds :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (u : List ℍ), skew u →
      ‖clipped u‖ ≤ A ∧ ‖angularLog (word u)‖ ≤ A := by
  obtain ⟨C,c⟩ := (isCompact_closedBall (0:ℍ) 1).exists_bound_of_continuousOn
    (Atlas.logQ_smooth 1).continuous.continuousOn
  refine ⟨2*|C| + 2*Real.pi,by positivity,fun u h => ⟨?_,?_⟩⟩
  · have q := c (word u) (by simp [Metric.mem_closedBall,word_unit h])
    rw [clipped,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [q,le_abs_self C,pi_pos]
  rw [(angularLog_spec (word_unit h)).2.1,roundDistance]
  linarith only [Real.arccos_le_pi (word u).re,abs_nonneg C]

def cutPrice := 2 * clipped_bounds.choose ^ 2 / clipped_agrees.choose ^ 3

theorem cutPrice_nonneg : 0 ≤ cutPrice :=
  div_nonneg (by positivity) (pow_nonneg clipped_agrees.choose_spec.1.le _)

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
