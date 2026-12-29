import KSVacuum.ExponentialDensityRadial

/-!
# Moving logarithm derivative as the imaginary part of a translated quaternion
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

variable (x y : Color) (i : Fin 3)

def vector : Q →L[ℝ] Color :=
  ContinuousLinearMap.pi fun i => (2 : ℝ) • innerSL ℝ (axisQ i)

theorem vector_coord (q : Q) : vector q i = tangentCoord i q := rfl

@[simp] theorem vector_embed : vector (embed x) = x := by
  funext i
  exact embed_coord x i

def angular (q : Q) := vector (logQ q)

theorem angular_deriv : HasFDerivAt angular vector 1 := by
  have t := vector.hasFDerivAt.comp (f := logQ) 1 logQ_deriv
  change HasFDerivAt angular (vector.comp (ContinuousLinearMap.id ℝ Q)) 1 at t
  rwa [ContinuousLinearMap.comp_id] at t

theorem angular_eq (p : SU2) : angular p = angle p := rfl

def frame (g : SU2) (x : Color) := (rotate x : Q) * (g : Q)

theorem frame_diff (g : SU2) : DifferentiableAt ℝ (frame g) x :=
  (show DifferentiableAt ℝ (fun y => (rotate y : Q)) x from
    (show ContDiffAt ℝ 1 (fun y => (rotate y : Q)) x from rotate_smooth 1 x).differentiableAt
      (by simp)).mul_const _

theorem frame_center : frame (rotate x)⁻¹ x = 1 := (rotate x).property.2

theorem move_deriv :
    HasFDerivAt (move (rotate x)⁻¹)
      (vector.comp (fderiv ℝ (frame (rotate x)⁻¹) x)) x := by
  have h : HasFDerivAt angular vector (frame (rotate x)⁻¹ x) := by
    rw [frame_center]
    exact angular_deriv
  exact h.comp (f := frame (rotate x)⁻¹) _ (frame_diff x _).hasFDerivAt

theorem move_apply :
    fderiv ℝ (move (rotate x)⁻¹) x y = vector (fderiv ℝ (frame (rotate x)⁻¹) x y) := by
  rw [(move_deriv x).fderiv]
  rfl

end KSVacuum.Atlas.ExponentialDensity
