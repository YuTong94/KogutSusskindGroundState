import KSVacuum.VarianceSymmetryDiscrepancy
import KSVacuum.RectFiberFormula

/-!
# Gauge invariance of the reconstructed Haar density, including the star determinant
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

theorem free_turn (h : GroupQ) (x : Color) :
    freeFactor (turn h x) = freeFactor x := by
  have t := turn_mass h x
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at t
  rw [freeFactor,freeFactor,t]

variable (b : Curvature V w.parent) (t : ‖y‖ < w.free/2)
include b t

theorem star_density_frame :
    P.reservedDensity (changeFrame V H) (P.pivot (changeFrame V H))
        (put (P.origin (changeFrame V H)) (P.moved H y)) w.star =
      P.reservedDensity V (P.pivot V) (put (P.origin V) y) w.star := by
  have b' := (curvature_frame H).mpr b
  obtain ⟨u,u'⟩ := P.moved_small H w y t
  have d := P.star_response_derivative V w y
    (P.reference_near V w.star w.box.pos.le u b w.enough)
  have d' := P.star_response_derivative (changeFrame V H) w (P.moved H y)
    (P.reference_near (changeFrame V H) w.star w.box.pos.le u' b' w.enough)
  have l : DifferentiableAt ℝ (P.starResponse (changeFrame V H) w (P.moved H y))
      (P.starFrame H 0) := by rw [map_zero]; exact d'.1
  have q := intertwining_det (P.starFrame_det H) d.1 l
    (EventuallyEq.of_eq (P.star_response_frame H V w y b t))
  rw [map_zero] at q
  rw [← d.2,← d'.2,q]

theorem jacobi_frame :
    P.jacobi w.star P.pivot P.origin (changeFrame V H,P.moved H y) =
      P.jacobi w.star P.pivot P.origin (V,y) := by
  change P.reservedDensity _ _ _ _ * (∏ r, freeFactor (P.moved H y r)) =
    P.reservedDensity _ _ _ _ * (∏ r, freeFactor (y r))
  refine congrArg₂ (· * ·) (P.star_density_frame H V w y b t) ?_
  exact prod_congr rfl fun i _ => free_turn (P.rootFrame H i.val.val.1)⁻¹ (y i)

end KSVacuum.Haar.Forest.Rect.Mesh
