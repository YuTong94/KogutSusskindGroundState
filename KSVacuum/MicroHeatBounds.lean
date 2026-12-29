import KSVacuum.MicroHeatGaussian
import KSVacuum.MicroHeatScale
import KSVacuum.MicroHeatMetric

/-!
# The microscopic one-link bounds with universal constants
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

def upperRatio : ℝ := 64 * exp (1/8)

theorem upperRatio_pos : 0 < upperRatio := by unfold upperRatio; positivity

variable {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
include ht hu

theorem oneLink_bounds (p q : GroupQ) :
    heatScale t * exp (-(9/2) * geodesic p q ^2/t) ≤ oneLink t p q ∧
    oneLink t p q ≤ upperRatio * heatScale t * exp (-(1/4)*geodesic p q ^2/t) := by
  obtain ⟨a,b⟩ := closed_bounds ht hu (classAngle_range (p*q⁻¹))
  have u := amplitude_bounds ht hu
  constructor
  · refine le_trans ?_ a
    rw [geodesic,show ∀ x : ℝ, -(9/2)*(2*x)^2 = -18*x^2 from fun x => by ring]
    exact mul_le_mul_of_nonneg_right u.1 (exp_pos _).le
  refine b.trans ?_
  rw [geodesic,show ∀ x : ℝ, -(1/4)*(2*x)^2 = -x^2 from fun x => by ring]
  exact mul_le_mul_of_nonneg_right u.2 (exp_pos _).le

/-- The lower bound holds on the entire group, including the cut locus. -/
theorem oneLink_gaussian (p q : GroupQ) :
    √(8*π) * t ^ (-((3:ℝ)/2)) * exp (-(9/2) * geodesic p q ^2/t) ≤ oneLink t p q ∧
    oneLink t p q ≤ upperRatio * √(8*π) * t ^ (-((3:ℝ)/2)) *
      exp (-(1/4)*geodesic p q ^2/t) := by
  rw [mul_assoc upperRatio (√(8*π)),← heatScale_rpow ht]
  exact oneLink_bounds ht hu p q

theorem oneLink_pos (p q : GroupQ) : 0 < oneLink t p q :=
  (mul_pos (heatScale_pos ht) (exp_pos _)).trans_le (oneLink_bounds ht hu p q).1

theorem oneLink_max (p q : GroupQ) : oneLink t p q ≤ upperRatio * heatScale t := by
  refine (oneLink_bounds ht hu p q).2.trans ?_
  apply mul_le_of_le_one_right (mul_nonneg upperRatio_pos.le (heatScale_pos ht).le)
  exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) ht.le)

end KSVacuum.Physical.PW.Micro
