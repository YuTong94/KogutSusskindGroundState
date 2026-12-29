import KSVacuum.RectHessianSupport

/-!
# Uniform exponential decay of the long-path contribution to each labeled derivative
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

def rootCost (k r d : ℕ) (α C J : ℝ) :=
  unitCost r d (α/2) (rate k r C) * (J * Real.exp (160*α))

include c in
theorem rootCost_nonneg : 0 ≤ rootCost k r d α C J :=
  mul_nonneg (unitCost_nonneg _ _ _ (rate_nonneg _ _ _)) (mul_nonneg c (Real.exp_pos _).le)

include p in
theorem compress_rate (e : 100 ≤ k) :
    Real.exp (-(α/2) * cutoff k L) ≤ Real.exp (160*α) * Real.exp (-(16*α)*L) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : (32:ℝ)*L ≤ cutoff k L + (320:ℝ) := by
    have a := Nat.mul_le_mul_left (L-10) e
    unfold cutoff
    exact_mod_cast (show 32*L ≤ (L-10)*k+320 by omega)
  linarith [mul_le_mul_of_nonneg_left h p.le]

include b h s p c q

theorem tail_entry :
    |entry (P.rootAction w (farPart A (cutoff k L)) V x) u j| ≤
      rootCost k r d α C J * Real.exp (-(16*α)*L) := by
  refine ((entry_le j).trans (P.tail_bound x w q b h s p c _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (compress_rate p L P.east.large) c) (unitCost_nonneg _ _ _ (rate_nonneg _ _ _))).trans_eq ?_
  unfold rootCost
  ring

theorem entry_parts :
    entry (P.rootAction w A V x) u j =
      entry (P.rootAction w (nearPart A (cutoff k L)) V x) u j +
      entry (P.rootAction w (farPart A (cutoff k L)) V x) u j := by
  have e : P.rootAction w A V x = P.rootAction w (nearPart A (cutoff k L)) V x +
      P.rootAction w (farPart A (cutoff k L)) V x := by
    funext y
    exact s.split (root x) p (cutoff k L) _
  rw [e]
  exact entry_add j (P.root_smooth x w q b h (s.near _) p c)
    (P.root_smooth x w q b h (s.far p _) (half_pos p) (by positivity))

end KSVacuum.Haar.Forest.Rect.Mesh
