import KSVacuum.VarianceSymmetryStars
import KSVacuum.RectFiberLinks

/-!
# The actual star response at the restored links intertwines the two frames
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

def starResponse (Z : P.Star → Angles) :=
  P.discrepancy V (P.restored V (P.pivot V) (put (P.origin V) y) w.star)
    Z (put (P.origin V) y) 1

theorem star_response_derivative
    (b : P.Nearby V (P.pivot V) (put (P.origin V) y) w.star) :
    DifferentiableAt ℝ (P.starResponse V w y) 0 ∧
      |(fderiv ℝ (P.starResponse V w y) 0).det|⁻¹ =
        P.reservedDensity V (P.pivot V) (put (P.origin V) y) w.star := by
  let U := put (P.origin V) y
  let Q := P.solves V (P.pivot V) U w.star
  have u : ∀ s, ‖Q s‖ ≤ w.star.radius := fun s =>
    (P.solved_bound s V (P.pivot V) U w.star b).le.trans (half_le_self w.star.positive.le)
  exact ⟨(P.variation_deriv V (P.pivot V) Q U 1 w.star b u).differentiableAt,
    P.reserved_volume V (P.pivot V) Q U 1 w.star b u⟩

variable (b : Curvature V w.parent) (t : ‖y‖ < w.free/2)
include b t

theorem restored_frame :
    P.restored (changeFrame V H) (P.pivot (changeFrame V H))
        (put (P.origin (changeFrame V H)) (P.moved H y)) w.star =
      P.onSlots H (P.restored V (P.pivot V) (put (P.origin V) y) w.star) := by
  have a := P.move_slots H (P.fields w V y)
  rw [← P.fields_frame H V w y b t,P.fields_separate,P.fields_separate] at a
  exact a

theorem star_response_frame :
    P.starFrame H ∘ P.starResponse V w y =
      P.starResponse (changeFrame V H) w (P.moved H y) ∘ P.starFrame H := by
  funext Z
  rw [Function.comp_apply,Function.comp_apply,starResponse,starResponse,P.restored_frame H V w y b t,
    P.moved_put,P.discrepancy_frame]

end KSVacuum.Haar.Forest.Rect.Mesh
