import KSVacuum.RectTreeTrace
import KSVacuum.RectFlatGap

/-!
# Uniform flat lower bound for the actual classical cover-cell limit
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}
variable {X Y : ℕ} {α : ℝ} (p : g.Repeats N X) (q : f.Repeats M Y)
  (j : CompleteGrid g f c B α) (hc : 0 < c)
open Finset
open Mesh Folding
variable {d : ℕ} [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh d N M T n m l) (w : Window d) (Z : P.Residual → Color)
  (s : Assignment D γ J (8192*B)) (b : 0 < B)
include p q j hc s b

theorem leading_gap :
    gapConstant d B * euclidean P Z ≤ leading D (Linearized.velocity P w Z) := by
  have u := curlCost_pos d
  have r := action_trace (curve_tangent P w Z) p q j hc s
  have e : 0 ≤ leading D (Linearized.velocity P w Z) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => s.positive _ _ (lifted_bounded _)
  have t := r.trans (mul_le_mul_of_nonneg_right
    (show (675:ℝ)/2*(8192*B) ≤ 384*(8192*B) by linarith) e)
  rw [gapConstant,inv_mul_le_iff₀ (by positivity)]
  refine (euclidean_le P Z).trans ?_
  rw [mul_assoc _ (384 * (8192*B)), mul_assoc 3 (curlCost d)]
  exact mul_le_mul_of_nonneg_left ((coercivity P w Z).trans (mul_le_mul_of_nonneg_left t u.le))
    (by norm_num)

theorem flat_bound (l : 0 < γ) :
    ∃ V : ℝ, gapConstant d B * euclidean P Z ≤ V ∧
      Tendsto (fun t : ℝ => t⁻¹^2 * classicalPart D (P.fields w 1 (t • Z))) (𝓝[≠] 0) (𝓝 V) :=
  ⟨_,leading_gap p q j hc P w Z s b,free_limit P w Z s l⟩

end KSVacuum.Haar.Forest.Rect.TreeChart
