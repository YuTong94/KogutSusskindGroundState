import KSVacuum.ExponentialDensityAmbient

/-!
# The differential from Hopf parameters to logarithmic link coordinates
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

open Set Real
open scoped Haar unitInterval
variable (p : Parameters) (x y : Color)

def atMid (x : Color) := ambient x * star (ambient center)
def fromCube (x : Color) := angular (atMid x)

theorem atMid_sample : atMid (project p) = (sample p * (sample mid)⁻¹ : SU2).val := rfl

@[simp] theorem atMid_center : atMid center = 1 := (sample mid).property.2

@[simp] theorem fromCube_center : fromCube center = 0 := by
  simp [fromCube,angular]

theorem fromCube_sample : fromCube (project p) = angle (sample p * (sample mid)⁻¹) := rfl

theorem atMid_smooth : ContDiffAt ℝ ω atMid center := ambient_smooth.mul contDiffAt_const

theorem fromCube_smooth : ContDiffAt ℝ 1 fromCube center := by
  have l : ContDiff ℝ 1 logQ := logQ_smooth 1
  exact vector.contDiff.contDiffAt.comp _ (l.contDiffAt.comp _ (atMid_smooth.of_le le_top))

theorem fromCube_apply :
    fderiv ℝ fromCube center x = vector
      (fderiv ℝ ambient center x * star (ambient center)) := by
  have h : HasFDerivAt angular vector (atMid center) := by
    rw [atMid_center]; exact angular_deriv
  have e := (h.comp (f := atMid) center (atMid_smooth.differentiableAt (by simp)).hasFDerivAt).fderiv
  unfold fromCube
  rw [show (fun y => angular (atMid y)) = angular ∘ atMid by rfl,e]
  unfold atMid
  rw [fderiv_mul_const' (ambient_smooth.differentiableAt (by simp))]
  rfl

end KSVacuum.Atlas.ExponentialDensity
