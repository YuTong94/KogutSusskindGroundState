import KSVacuum.VarianceSymmetryDensity

/-!
# The determinant at every individual reserved star is unchanged by a parent frame
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Perturbed.Variance
variable {k n m l N M T : ℕ}
variable (P : Mesh k N M T n m l) (H : Vert n m l → GroupQ) (V B : Edge n m l → GroupQ)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (X : P.Slot → GroupQ) (Y Z : P.Star → Angles) (R : P.Residual → GroupQ)
  (s : P.Star) (j : Fin 6)
variable (w : Window k) (y : P.Residual → Color)
open Atlas.ArrayChart

def starAngle (h : GroupQ) : Angles →L[ℝ] Angles :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj i).comp ((turn h).comp (column j))

theorem starAngle_inverse (h : GroupQ) :
    (starAngle h⁻¹).comp (starAngle h) = ContinuousLinearMap.id ℝ Angles := by
  ext Y i j
  change turn h⁻¹ (turn h (column j Y)) i = _
  rw [turn_inverse]
  rfl

theorem starAngle_det (h : GroupQ) : (starAngle h).det ≠ 0 := by
  have u : (starAngle h⁻¹).det * (starAngle h).det = 1 := by
    change (starAngle h⁻¹).toLinearMap.det * (starAngle h).toLinearMap.det = _
    rw [← LinearMap.det_comp]
    change ((starAngle h⁻¹).comp (starAngle h)).det = _
    rw [starAngle_inverse]
    exact LinearMap.det_id
  intro t
  rw [t,mul_zero] at u
  exact zero_ne_one u

def starJacOp (s : P.Star) :=
  P.starDerivative V (P.pivot V) (P.solves V (P.pivot V) (put (P.origin V) y) w.star)
    (put (P.origin V) y) s

theorem starJac_deriv (u : y ∈ coords w.free P.Residual) (b : Curvature V w.parent) :
    HasFDerivAt (P.starResponse V w y)
      (ContinuousLinearMap.pi fun s =>
        (P.starJacOp V w y s).comp (ContinuousLinearMap.proj s)) 0 := by
  let U := put (P.origin V) y
  let Q := P.solves V (P.pivot V) U w.star
  have a := P.reference_near V w.star w.box.pos.le u b w.enough
  have q : ∀ s, ‖Q s‖ ≤ w.star.radius := fun s =>
    (P.solved_bound s V (P.pivot V) U w.star a).le.trans (half_le_self w.star.positive.le)
  exact P.variation_deriv V (P.pivot V) Q U 1 w.star a q

variable (b : Curvature V w.parent) (t : ‖y‖ < w.free/2)
include b t

theorem starJac_intertwines :
    (starAngle (H s.val)⁻¹).comp (P.starJacOp V w y s) =
      (P.starJacOp (changeFrame V H) w (P.moved H y) s).comp (starAngle (H s.val)⁻¹) := by
  obtain ⟨u,u'⟩ := P.moved_small H w y t
  have d := P.starJac_deriv V w y u b
  have d' := P.starJac_deriv (changeFrame V H) w (P.moved H y) u' ((curvature_frame H).mpr b)
  have l := (P.starFrame H).hasFDerivAt.comp 0 d
  rw [P.star_response_frame H V w y b t] at l
  have a : (P.starFrame H) 0 = 0 := map_zero _
  rw [← a] at d'
  have q := l.unique (d'.comp 0 (P.starFrame H).hasFDerivAt)
  apply ContinuousLinearMap.ext
  intro X
  exact congrArg (fun T : (P.Star → Angles) →L[ℝ] (P.Star → Angles) => T (fun _ => X) s) q

theorem starJac_frame :
    jac (recenter (P.coefficients (changeFrame V H) (P.pivot (changeFrame V H))
        (put (P.origin (changeFrame V H)) (P.moved H y)) s)
      (P.solves (changeFrame V H) (P.pivot (changeFrame V H))
        (put (P.origin (changeFrame V H)) (P.moved H y)) w.star s)) =
      jac (recenter (P.coefficients V (P.pivot V) (put (P.origin V) y) s)
        (P.solves V (P.pivot V) (put (P.origin V) y) w.star s)) := by
  have d (R S : Angles →L[ℝ] Angles) : R.det * S.det = (R.comp S).det :=
    (LinearMap.det_comp R.toLinearMap S.toLinearMap).symm
  change (P.starJacOp (changeFrame V H) w (P.moved H y) s).det = (P.starJacOp V w y s).det
  apply mul_left_cancel₀ (starAngle_det (H s.val)⁻¹)
  rw [mul_comm (starAngle (H s.val)⁻¹).det
    (P.starJacOp (changeFrame V H) w (P.moved H y) s).det,d,d,
    P.starJac_intertwines H V s w y b t]

end KSVacuum.Haar.Forest.Rect.Mesh
