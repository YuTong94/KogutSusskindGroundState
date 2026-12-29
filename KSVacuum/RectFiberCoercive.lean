import KSVacuum.RectFiberRange
import KSVacuum.RectFoldSum

/-!
# A nonlinear bound for the full array of free variables by child curvature
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable {B C : Edge n m l → GroupQ} {y y' : P.Residual → Color} {v : Vert n m l}
  {R W : P.Residual → GroupQ} (L : Patch k) (w : Window k)
open Atlas.ArrayChart
open Folding

theorem residual_le (f : Edge N M T → ℝ) (q : ∀ e, 0 ≤ f e) :
    ∑ a : P.Residual, f a.val.val ≤ ∑ e, f e := by
  let g (a : P.Residual) := a.val.val
  have w : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext h)
  rw [← Finset.sum_image (f := f) w.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => q i)

theorem free_defect (e : P.Residual) (b : Curvature B w.parent) (a : y ∈ coords w.free P.Residual) :
    ‖y e‖ ≤ logCost * defect P (P.fields w B y) e.val.val := by
  rw [defect,P.fields_fixed,P.fields_block B w b a,P.fields_free]
  have p := angle_bound (rotate (y e) * P.origin B e) (P.origin B e)
  rw [mul_inv_cancel_right,w.box.inverse (y e) (mem_ball_zero_iff.mp (a e (Set.mem_univ e)))] at p
  simp only [origin,separate_eq] at p
  exact p

def curlCost (k : ℕ) := logCost ^ 2 * energyCost k

theorem curlCost_pos (k : ℕ) : 0 < curlCost k :=
  mul_pos (pow_pos logCost_pos _) (energyCost_pos k)

theorem free_squares (b : Curvature B w.parent) (a : y ∈ coords w.free P.Residual) :
    ∑ e, ‖y e‖^2 ≤ curlCost k * ∑ x, squares (P.fields w B y) x := by
  let U := P.fields w B y
  refine (Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    pow_le_pow_left₀ (norm_nonneg _) (P.free_defect w e b a) 2)).trans ?_
  simp only [mul_pow,← Finset.mul_sum,curlCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (P.residual_le (fun e => defect P U e ^ 2) (fun _ => sq_nonneg _)).trans
    (defect_sum P U)

end KSVacuum.Haar.Forest.Rect.Mesh
