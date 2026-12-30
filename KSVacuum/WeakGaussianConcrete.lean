import KSVacuum.WeakGaussianColumnBudget
import KSVacuum.WeakGaussianTimeBudget

/-!
# Uniform row and translated column bounds for the actual finite forest stencil
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


open CircleLog
variable {d n m l q N M T W : ℕ}
  [NeZero N] [NeZero M] [NeZero W] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  {P : Mesh d N M W n m 2} {Q : Mesh d N M T n m l}
  (h : MeshTiling P Q) (hl : l = q*2)

open Uneven.Slab.Elliptic.Exhaustion
variable (hq : 0 < q) (straight : ∀ i, Q.time.axis.t i = i*d)

open TreeChart Hessian.Cover
variable (w : Window d)

def stencilPrice (w : Window d) := max (2 * motion w) (2 * motion w * (exp 5 * cellCost d 1))

include straight in
theorem unwound_columns (u : 8 < q) (p : Index) (i : P.Residual) :
    Mass (column (@root N M W) (unwound h hl hq w) p i)
      (2 * motion w * (exp 5 * cellCost d 1)) := by
  have a := ((column_mass p i).scale (exp_pos 5).le).pairs
    (mul_nonneg zero_le_two (motion_nonneg w))
    (fun v => unwound_rows Q w h hl hq straight u (link root p v))
  apply a.mono
  · intro z
    unfold column
    split <;> positivity
  intro z
  rw [column]
  split
  · rename_i e
    by_cases b : unwound h hl hq w (link root p z.1) z.2 = 0
    · simp [b]
    rw [← e]
    exact le_mul_of_one_le_left (abs_nonneg _) (column_support h hl hq w p z.1 z.2 b)
  exact a.nonneg z

include straight in
theorem concrete (u : 8 < q) (e : W = 2*d) :
    Stencil (@root N M W) (unwound h hl hq w) (stencilPrice w) 5 where
  nonneg := le_max_of_le_left (mul_nonneg zero_le_two (motion_nonneg w))
  rows p := (unwound_rows Q w h hl hq straight u p).cost (le_max_left _ _)
  columns p i := (unwound_columns h hl hq straight w u p i).cost (le_max_right _ _)
  time := unwound_time h hl hq w e

end Cells

end KSVacuum.Weak.Gaussian
