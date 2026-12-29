import KSVacuum.VarianceSymmetryPowers
import KSVacuum.RectMarginDepth

/-!
# Logarithmic Taylor windows at weak coupling
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Weak (η)
variable {k j r : ℕ} {z μ ρ C E U A : ℝ}

/-- An upper bound for the angles on a tree box, allowing a polynomial
in the logarithmic window size and the actual coarse spacing. -/
def windowAngle (k : ℕ) (μ ρ U : ℝ) (r : ℕ) (z : ℝ) :=
  U * ((logBox μ z:ℝ)+10)^r * threshold ρ (k*z)

theorem windowAngle_nonneg (hz : 0 < z) (hρ : 0 < ρ) (hU : 0 ≤ U) :
    0 ≤ windowAngle k μ ρ U r z := by
  rw [windowAngle,threshold]
  positivity

theorem windowAngle_small (hμ : 0 < μ) (hρ : 0 < ρ) (hU : 0 ≤ U) (k r : ℕ) :
    Weak.small fun z => windowAngle k μ ρ U r z ≤ z^((46:ℝ)/100) := by
  have d : 0 < η - 46/100 := by norm_num [Weak.η]
  have p : 0 ≤ U * (k:ℝ)^η * ρ := by positivity
  apply (logBox_decay hμ p r d zero_lt_one).mono
  intro z hz _ b
  have u := mul_le_mul_of_nonneg_right b (rpow_nonneg hz.le ((46:ℝ)/100))
  rw [one_mul,mul_assoc _ (z^(η-46/100)),← rpow_add hz,sub_add_cancel] at u
  rw [windowAngle,threshold_mul hz,threshold]
  exact le_trans (le_of_eq (by ring)) u

def taylorAllowance (k : ℕ) (μ ρ U : ℝ) (r : ℕ) (E C z : ℝ) (j : ℕ) :=
  E * exp (-μ * logBox μ z) + C * (windowAngle k μ ρ U r z)^(11-2*j)

theorem taylorAllowance_four (hz : 0 < z) (u : z ≤ 1) (hμ : 0 < μ) (hρ : 0 < ρ)
    (hU : 0 ≤ U) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (b : windowAngle k μ ρ U r z ≤ z^((46:ℝ)/100)) (hj : j ≤ 4) :
    taylorAllowance k μ ρ U r E C z j ≤ (E+C) * z^(5-j) :=
  taylor_power_tail hz u hj hC hE (windowAngle_nonneg hz hρ hU) b (logBox_exp hμ hz)

theorem logBox_loss_four (hk : 0 < k) (hz : 0 < z) (u : z ≤ 1)
    (hμ : 0 < μ) (hρ : 0 < ρ) (hU : 0 ≤ U) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (b : windowAngle k μ ρ U r z ≤ z^((46:ℝ)/100)) :
    cellLoss k z (A * exp (-μ * logBox μ z)) (taylorAllowance k μ ρ U r E C z) ≤
      (5*(E+C) + A/k) * z^4 :=
  cellLoss_four hk hz (fun _ hj => taylorAllowance_four hz u hμ hρ hU hE hC b hj)
    (mul_le_mul_of_nonneg_left (logBox_exp hμ hz) hA)

theorem logBox_loss_small (hk : 0 < k) (hμ : 0 < μ) (hρ : 0 < ρ)
    (hU : 0 ≤ U) (hE : 0 ≤ E) (hC : 0 ≤ C) (hA : 0 ≤ A) (r : ℕ) :
    Weak.small fun z =>
      cellLoss k z (A * exp (-μ * logBox μ z)) (taylorAllowance k μ ρ U r E C z) ≤
        (5*(E+C) + A/k) * z^4 :=
  (windowAngle_small hμ hρ hU k r).mono fun _ hz u b =>
    logBox_loss_four hk hz u.le hμ hρ hU hE hC hA b

end KSVacuum.Haar.Forest.Rect.Mesh
