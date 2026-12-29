import KSVacuum.ExponentialDensityEigen

/-!
# Differential of the two scalar coefficients times the quaternion basis
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

variable (x y : Color) (i : Fin 3)

theorem half_diff (h : x ≠ 0) : DifferentiableAt ℝ half x :=
  embed.differentiableAt.norm ℝ (norm_pos_iff.mp (half_positive x h))

theorem c_diff (h : x ≠ 0) : DifferentiableAt ℝ c x := (half_diff x h).cos

theorem s_diff (h : x ≠ 0) : DifferentiableAt ℝ s x :=
  by
    unfold s
    simp only [div_eq_mul_inv]
    exact (half_diff x h).sin.mul ((half_diff x h).inv (half_positive x h).ne')

def rate (x y : Color) := fderiv ℝ c x y • (1 : Q) + (s x • embed y + fderiv ℝ s x y • embed x)

theorem rate_apply (h : x ≠ 0) :
    fderiv ℝ (fun v => (rotate v : Q)) x y = rate x y := by
  let f (v : Color) := c v • (1 : Q)
  have e : (fun v => (rotate v : Q)) = f + s • ⇑embed := funext rotate_explicit
  have a : DifferentiableAt ℝ f x := (c_diff x h).smul_const _
  have b := s_diff x h
  rw [e,fderiv_add a (b.smul embed.differentiableAt),fderiv_smul b embed.differentiableAt,
      embed.hasFDerivAt.fderiv]
  unfold f
  rw [fderiv_smul_const (c_diff x h)]
  rfl

theorem frame_apply (h : x ≠ 0) :
    fderiv ℝ (frame (rotate x)⁻¹) x y = rate x y * star (rotate x : Q) := by
  have u := (show ContDiffAt ℝ 1 (fun y => (rotate y : Q)) x from rotate_smooth 1 x).differentiableAt
    (by simp)
  rw [show frame (rotate x)⁻¹ = fun a => (rotate a : Q) * star (rotate x : Q) by rfl,
      fderiv_mul_const' u]
  exact congrArg (· * star (rotate x : Q)) (rate_apply x y h)

end KSVacuum.Atlas.ExponentialDensity
