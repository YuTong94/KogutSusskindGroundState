import KSVacuum.ExponentialDensityPoint

/-!
# Normalized Haar density for the radius-two quaternion sphere
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

open Set Real
open scoped Haar unitInterval
variable (p : Parameters) (x y : Color)
open Metric
open scoped ENNReal
variable {d : ℝ} (h : LinkBox d) {V S : Set Color}

include h

theorem total_one : total d center = 1 := by
  obtain ⟨V,v,a⟩ := local_sheet h
  apply pointwise (total_cont d) v
  intro S e m
  have w (x) (hx : x ∈ S) :
      HasFDerivWithinAt fromCube (fderiv ℝ fromCube x) S x :=
    ((a.smooth x (e hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [same_mass h a e m,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume m w
    (a.injective.mono e)]
  rfl

theorem scale : linkScale d = 1/(16*π^2) := by
  have t := congrArg ENNReal.toReal (total_one h)
  rw [total,fromCube_det,fromCube_center,haarJac_zero,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofReal h.scale_pos.le,
    abs_of_pos (by positivity),ENNReal.toReal_one] at t
  rw [eq_div_iff (by positivity)]
  exact (mul_comm ..).trans t

theorem formula :
    haarJac d x = 1/(16*π^2) * Real.sinc (√(x 0^2+x 1^2+x 2^2)/2)^2 := by
  rw [haarJac,scale h,linkJac_formula,half_square]
  have e : 0 ≤ half x := norm_nonneg _
  rw [show 4 * half x ^ 2 = (2 * half x)^2 by ring,
    Real.sqrt_sq (by positivity),mul_div_cancel_left₀ _ two_ne_zero]

end KSVacuum.Atlas.ExponentialDensity
