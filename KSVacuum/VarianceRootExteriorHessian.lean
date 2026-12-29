import KSVacuum.VarianceRootDistance
import KSVacuum.VarianceRootLabel

/-!
# The classical Hessian decays both off diagonal and into the agreement region
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable {P : Mesh k N M T n m l} {x : Vert N M T} {v : Vert n m l}
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
open Perturbed.Variance.Roots
variable {w : Window k} {α β B μ : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ} {S : ℕ}
  (b : Curvature V w.parent) (b' : Curvature W w.parent) (h : ‖u‖ ≤ w.core)
  (p : 0 < α) (l₀ : μ ≤ α) (a : Agree v S V W)
variable {F : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}

theorem move_depth (i : P.Scalar) (a : Agree v S V W)
    (e : P.scalarGrid.dist (P.representative v) i ≤ S) :
    Agree (P.location i) (S-P.scalarGrid.dist (P.representative v) i) V W := by
  have n := (P.scalar_iff (P.representative v) i).mp le_rfl
  rw [P.representative_location] at n
  exact a.move n (by omega)

include b b' h p l₀ a in
theorem Decays.depth_pair (y : P.Decays w 2 α B F) (i j : P.Scalar) :
    |matrix (F V) u i j - matrix (F W) u i j| ≤
      2*B * depthWeight P.scalarGrid μ (P.representative v) S i *
        attenuate P.scalarGrid (α/2) i j := by
  let D := diameter P.scalarGrid ![j,i]
  let L := S-P.scalarGrid.dist (P.representative v) i
  have t : |entry (F V) u ![j,i] - entry (F W) u ![j,i]| ≤
      2 * B * exp (-(4*α)*D - α*L) := by
    by_cases e : P.scalarGrid.dist (P.representative v) i ≤ S
    · exact y.exterior b b' h ![j,i] 1 L (move_depth i a e)
    have z : L = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge e)
    rw [z,Nat.cast_zero,mul_zero,sub_zero,two_mul,add_mul]
    exact (abs_sub _ _).trans (add_le_add (y.bound b h _) (y.bound b' h _))
  rw [← Coordinates.pair,← Coordinates.pair]
  apply t.trans
  rw [mul_assoc (2*B),depthWeight,attenuate,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two y.nonneg)
  have d : P.scalarGrid.d i j ≤ (D : ℝ) :=
    Nat.cast_le.mpr (show P.scalarGrid.dist i j ≤ D from Coordinates.within P.scalarGrid ![j,i] 1 0)
  apply exp_le_exp.mpr
  change -(4*α)*D - α*L ≤ -μ*(L:ℝ) + -(α/2)*P.scalarGrid.d i j
  linarith only [mul_le_mul_of_nonneg_left d p.le,
    mul_le_mul_of_nonneg_right l₀ (Nat.cast_nonneg L : (0:ℝ) ≤ L),
    mul_nonneg p.le (Nat.cast_nonneg D : (0:ℝ) ≤ D)]

end KSVacuum.Haar.Forest.Rect.Mesh
