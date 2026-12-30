import KSVacuum.WeakGaussianUnwind
import KSVacuum.CoverKernelMass

/-!
# Uniform absolute row sums from the operator norm of the linearized chart
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells

open Linearized
variable {d n m l N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh d N M T n m l) (w : Window d)

open Linearized Hessian.Cover

theorem coefficients_bound (e : Edge N M T) :
    (∑ i, |coefficient P w e i|) ≤ 2*motion w := by
  let Y : P.Residual → Color := fun i _ => if 0 ≤ coefficient P w e i then 1 else -1
  have a : ‖Y‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    unfold Y
    split <;> norm_num
  have b : (∑ i, |coefficient P w e i|) = colour (Linearized.velocity P w Y e) 0 := by
    rw [channel_sum]
    apply sum_congr rfl
    intro i _
    unfold Y
    split
    · rename_i h
      rw [abs_of_nonneg h,mul_one]
    rename_i h
    rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]
  rw [b]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (TreeChart.colour_bound _ _).trans (mul_le_mul_of_nonneg_left
    ((velocity_bound P w e Y).trans (mul_le_of_le_one_right (motion_nonneg w) a)) zero_le_two)

section
variable {q W : ℕ} [NeZero W] {P₀ : Mesh d N M W n m 2}
  (h : MeshTiling P₀ P) (hl : l = q*2) (hq : 0 < q)
  (straight : ∀ i, P.time.axis.t i = i*d)

include straight in
theorem unwound_rows (u : 8 < q) (p : Uneven.Slab.Elliptic.Exhaustion.Index) :
    Mass (fun z => |unwound h hl hq w p z|) (2*motion w) := by
  have b := unwind_sum h hl hq straight w u p (fun _ x => |x|) (fun _ => abs_zero)
  exact ⟨fun _ => abs_nonneg _,b.summable,b.tsum_eq.le.trans (coefficients_bound P w _)⟩
end

end Cells

end KSVacuum.Weak.Gaussian
