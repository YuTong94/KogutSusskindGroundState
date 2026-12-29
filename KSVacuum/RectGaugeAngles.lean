import KSVacuum.RectGaugeLinks

/-!
# Equivariance of the translated free and reserved exponential coordinates
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)
variable (X : P.Slot → GroupQ) (Y : P.Star → Angles) (R : P.Residual → GroupQ)

def moved (y : P.Residual → Color) (e : P.Residual) :=
  turn (P.rootFrame H e.val.val.1)⁻¹ (y e)

def movedStar (Y : P.Star → Angles) (s : P.Star) : Angles :=
  fun i j => turn (H s.val)⁻¹ (column j (Y s)) i

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem moved_column : column j (P.movedStar H Y s) = turn (H s.val)⁻¹ (column j (Y s)) := rfl

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem moved_bound : ‖P.movedStar H Y s‖ ≤ 2 * ‖Y s‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have h : ‖column j (Y s)‖ ≤ ‖Y s‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro a
    exact (norm_le_pi_norm (Y s a) j).trans (norm_le_pi_norm _ _)
  exact (norm_le_pi_norm (turn (H s.val)⁻¹ (column j (Y s))) i).trans
    ((turn_norm _ _).trans (mul_le_mul_of_nonneg_left h (by norm_num)))

theorem moved_put :
    put (P.origin (changeFrame V H)) (P.moved H y) = P.onFree H (put (P.origin V) y) := by
  rw [P.origin_frame]
  funext e
  simp [put,moved,onFree,turn_rotate,mul_assoc]

theorem moved_perturbed : P.perturbed (P.onSlots H X) (P.movedStar H Y) =
    P.onSlots H (P.perturbed X Y) := by
  funext a
  simp [perturbed,moved_column,onSlots,turn_rotate,mul_assoc]

theorem assemble_frame :
    changeFrame (P.assemble X Y R 1) (P.rootFrame H) =
      P.assemble (P.onSlots H X) (P.movedStar H Y) (P.onFree H R) 1 := by
  apply P.separate.injective
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [P.move_tree _ _ (by rw [P.separate_assemble]),P.separate_assemble]
  · rw [P.move_slots,P.separate_assemble,P.separate_assemble,P.moved_perturbed]
  rw [P.move_free,P.separate_assemble,P.separate_assemble]

end KSVacuum.Haar.Forest.Rect.Mesh
