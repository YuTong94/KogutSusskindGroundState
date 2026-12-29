import KSVacuum.ExponentialDensityMidpoint

/-!
# Differentiating the Hopf radii and phases at the calibration point
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

open Set Real
open scoped Haar unitInterval
variable (p : Parameters) (x y : Color)

def slot (i : Fin 3) : Color →L[ℝ] ℝ := ContinuousLinearMap.proj i

theorem slot_apply (i : Fin 3) : slot i x = x i := rfl

theorem slot_deriv (i : Fin 3) : HasFDerivAt (fun x : Color => x i) (slot i) center :=
  hasFDerivAt_apply i center

theorem reciprocal : 1 / (2*r) = r := by
  rw [div_eq_iff (by have := r_pos; positivity : 2*r ≠ 0)]
  nlinarith [r_square]

theorem first_radius :
    HasFDerivAt (fun x : Color => √(x 0)) (r • slot 0) center := by
  have e := (slot_deriv 0).sqrt (by norm_num [center])
  rw [← reciprocal]
  exact e

theorem second_radius :
    HasFDerivAt (fun x : Color => √(1-x 0)) (-(r • slot 0)) center := by
  have e := ((slot_deriv 0).const_sub 1).sqrt (by norm_num [center])
  simp only [center,show (1:ℝ)-1/2 = 1/2 by norm_num,smul_neg] at e
  rw [← reciprocal]
  exact e

theorem cos_phase (i : Fin 3) :
    HasFDerivAt (fun x : Color => Real.cos (2*π*x i)) (0 : Color →L[ℝ] ℝ) center := by
  have e := ((slot_deriv i).const_smul (2*π)).cos
  change HasFDerivAt _ (-Real.sin (2*π*(1/2)) • _) center at e
  rw [show 2*π*(1/2)=π by ring,Real.sin_pi,neg_zero,zero_smul] at e
  exact e

theorem sin_phase (i : Fin 3) :
    HasFDerivAt (fun x : Color => Real.sin (2*π*x i)) ((-1:ℝ) • (2*π) • slot i) center := by
  have e := ((slot_deriv i).const_smul (2*π)).sin
  change HasFDerivAt _ (Real.cos (2*π*(1/2)) • _) center at e
  rw [show 2*π*(1/2)=π by ring,Real.cos_pi] at e
  exact e

end KSVacuum.Atlas.ExponentialDensity
