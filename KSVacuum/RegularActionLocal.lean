import KSVacuum.RegularActionEnvelope

/-!
# A local curvature bound with one factor measured by the global Wilson energy
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Finset Real Folding
variable {N M T : ℕ} (U : Edge N M T → GroupQ) (x : Vert N M T)
  (i j : Fin 3) {r : ℕ} {δ γ : ℝ}
def localSize (δ : ℝ) (r : ℕ) := min δ (√(windowSum (squares U) r x))

theorem localSize_le : localSize U x δ r ≤ δ := min_le_left _ _

theorem localSize_nonneg (p : 0 ≤ δ) : 0 ≤ localSize U x δ r :=
  le_min p (sqrt_nonneg _)

theorem localSize_bound (q : Curvature U δ) : LocalBound U x r (localSize U x δ r) :=
  fun y h i j => le_min (q.face y i j) (local_sqrt U x r y h i j)

variable [NeZero N] [NeZero M] [NeZero T]

theorem localSize_sq (h : 0 < γ) (p : 0 ≤ δ) (r : ℕ) :
    localSize U x δ r ^ 2 ≤ exp (γ*r) * envelope U x γ := by
  have k : 0 ≤ windowSum (squares U) r x :=
    (squares_nonneg U x).trans (window_member (squares_nonneg U) (.refl _))
  have e := pow_le_pow_left₀ (localSize_nonneg U x p)
    (show localSize U x δ r ≤ √(windowSum (squares U) r x) from min_le_right _ _) 2
  rw [sq_sqrt k] at e
  have w := (window_sum U x h).le_tsum r (fun _ _ => window_nonneg U x)
  refine e.trans (le_trans ?_ (mul_le_mul_of_nonneg_left w (exp_pos (γ*r)).le))
  rw [window,← mul_assoc,← exp_add,neg_mul,add_neg_cancel,exp_zero,one_mul]

theorem localSize_quartic (h : 0 < γ) (p : 0 ≤ δ) (r : ℕ) :
    localSize U x δ r ^ 4 ≤ δ^2 * (exp (γ*r) * envelope U x γ) := by
  rw [show 4 = 2+2 from rfl,pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (localSize_nonneg U x p) (localSize_le U x) _)
    (localSize_sq U x h p r) (sq_nonneg _) (sq_nonneg _)

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
