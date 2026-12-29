import KSVacuum.RectHessianCounting

/-!
# Keeping the diameter, exterior distance, and displacement to the summation root
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {d : ℕ} {α C J R : ℝ} {A : Coefficient d}
  (w : Window k) (q : Bounds w r C)
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  (b : Curvature V w.parent) (h : ‖u‖ ≤ w.core)
  (s : Controlled A α J) (p : 0 < α) (c : 0 ≤ J)
variable (j : Fin r → P.Scalar) (i : Fin r) (L : ℕ)

include p in
theorem reserve (B : ℝ) (bB : 0 ≤ B) (R : ℕ) (t : P.labelRadius v j ≤ R)
    (a : L ≤ 2*R) :
    B * Real.exp (-(16*α)*R) ≤ B * Real.exp (-(4*α)*diameter P.scalarGrid j - α*L) *
      Real.exp (-α*P.siteDist v (j i)) := by
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ bB
  rw [Real.exp_le_exp]
  have b₁ : (diameter P.scalarGrid j : ℝ) ≤ 2*R := by
    exact_mod_cast (P.diameter_radius v j).trans (Nat.mul_le_mul_left _ t)
  have b₂ : (P.siteDist v (j i) : ℝ) ≤ R := by exact_mod_cast (P.radius_member v j i).trans t
  have a' : (L:ℝ) ≤ 2*R := by exact_mod_cast a
  nlinarith [mul_le_mul_of_nonneg_left a' p.le,mul_le_mul_of_nonneg_left b₁ p.le,
    mul_le_mul_of_nonneg_left b₂ p.le,mul_nonneg p.le (Nat.cast_nonneg (α := ℝ) R)]

include b h s p c q
variable [NeZero r]

theorem labeled_weight :
    |entry (P.rootAction w A V x) u j| ≤ rootCost k r d α C J *
      Real.exp (-(4*α)*diameter P.scalarGrid j) * Real.exp (-α*P.siteDist (P.parentCell x) (j i)) := by
  refine (P.labeled_bound x w q b h s p c j).trans ?_
  simpa only [Nat.cast_zero,mul_zero,sub_zero] using P.reserve (P.parentCell x) p j i 0
    (rootCost k r d α C J) (rootCost_nonneg c) _ le_rfl (Nat.zero_le _)

theorem exterior_weight (b' : Curvature W w.parent) (e : Agree (P.location (j i)) L V W) :
    |entry (P.rootAction w A V x) u j - entry (P.rootAction w A W x) u j| ≤
      2 * rootCost k r d α C J * Real.exp (-(4*α)*diameter P.scalarGrid j - α*L) *
        Real.exp (-α*P.siteDist (P.parentCell x) (j i)) := by
  let v := P.parentCell x
  let t := P.siteDist v (j i)
  let R := P.labelRadius v j
  have tR : t ≤ R := P.radius_member v j i
  have a := P.reserve v p j i L (2 * rootCost k r d α C J)
    (mul_nonneg (by norm_num) (rootCost_nonneg c))
  by_cases wL : L ≤ 2*R
  · refine le_trans (abs_sub _ _) (le_trans ?_ (a R le_rfl wL))
    rw [mul_assoc,two_mul]
    exact add_le_add (P.labeled_bound x w q b h s p c j) (P.labeled_bound x w q b' h s p c j)
  have n : Near t (P.location (j i)) v := by
    rw [← torus_iff,Grid.sym]
    exact le_rfl
  exact (P.root_exterior x w q b h s p c j (L-t) b' (e.move n (by omega))).trans
    (a (L-t) (show R ≤ _ by omega) (by omega))

end KSVacuum.Haar.Forest.Rect.Mesh
