import KSVacuum.ExponentialDensityLog

/-!
# The radial direction of the right-translated exponential has eigenvalue one
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

variable (x y : Color) (i : Fin 3)

local instance : NormedAlgebra ℚ Q := .restrictScalars ℚ ℝ _

theorem frame_ray (t : ℝ) :
    frame (rotate x)⁻¹ ((t+1) • x) = exp (t • embed x) := by
  have p : exp (embed x) * ((rotate x)⁻¹ : SU2).val = 1 := by
    rw [← rotate_val]
    exact frame_center x
  rw [frame,rotate_val,map_smul,add_smul,one_smul,
    exp_add_of_commute ((Commute.refl _).smul_left t),mul_assoc,p,mul_one]

theorem radial_frame :
    fderiv ℝ (frame (rotate x)⁻¹) x x = embed x := by
  have u : HasDerivAt (fun t : ℝ => (t+1) • x) x 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).add_const 1).smul_const x
  have p := frame_diff x (rotate x)⁻¹
  have b : HasFDerivAt (frame (rotate x)⁻¹) (fderiv ℝ (frame (rotate x)⁻¹) x)
      (((0:ℝ)+1) • x) := by simpa using p.hasFDerivAt
  have d := b.comp_hasDerivAt (f := fun t : ℝ => (t+1) • x) 0 u
  have v : HasDerivAt (fun t : ℝ => frame (rotate x)⁻¹ ((t+1) • x)) (embed x) 0 := by
    simp only [frame_ray]
    simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const (embed x) (0 : ℝ)
  exact d.unique v

theorem radial_eigen : fderiv ℝ (move (rotate x)⁻¹) x x = x := by
  rw [move_apply,radial_frame,vector_embed]

end KSVacuum.Atlas.ExponentialDensity
