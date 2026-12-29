import KSVacuum.RectBranchSmooth
import KSVacuum.HessianChartTagBound

/-!
# Spatial decay for arbitrary joint derivatives with one fixed free label
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian Hessian.Coordinates Jets Metric Finset
variable {k n m l r N M T : ℕ}
  {V W : Edge n m l → GroupQ} {X Y : Edge n m l → Color}
  (w : Window k) {ε δ : ℝ}
variable (P : Mesh k N M T n m l) (x : Vert N M T)
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
  {d : ℕ} {α C J R : ℝ} {A : Coefficient d}
  (q : Bounds w (r+1) C)
  {u : P.Scalar → ℝ} (b : Curvature V (w.parent/2)) (h : ‖u‖ ≤ w.core)
  (g : ‖X‖ ≤ w.parentRadius)
  (s : Controlled A α J) (p : 0 < α) (c : 0 ≤ J)
open ArrayChart
variable (i : P.Scalar)

include q b h g s p c

theorem tagged_root :
    ‖iteratedFDeriv ℝ r (tagged (P.jointRoot w A V x) i) (X,u)‖ ≤
      rootCost k (r+1) d α C J * Real.exp (-α*P.siteDist (P.parentCell x) i) := by
  let L := P.siteDist (P.parentCell x) i
  let U := P.jointRoot w (nearPart A (cutoff k L)) V x
  let W := P.jointRoot w (farPart A (cutoff k L)) V x
  have a : ContDiffAt ℝ (↑(r+1 : ℕ)) U (X,u) :=
    P.joint_smooth w x q b h g (s.near _) p c
  have y : ContDiffAt ℝ (↑(r+1 : ℕ)) W (X,u) :=
    P.joint_smooth w x q b h g (s.far p _) (half_pos p) (by positivity)
  have z := tagged_zero i a (fun _ _ _ hx =>
    P.short_unchanged x w ![i] 0 L le_rfl hx)
  have e : P.jointRoot w A V x = U+W := by
    funext t
    exact s.split (root x) p (cutoff k L) _
  rw [e,tagged_add i a y,z,zero_add]
  refine ((tagged_bound i y).trans
    (P.joint_bound w x q b h g (s.far p _) (half_pos p) (by positivity))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (compress_rate p L P.east.large) c) (unitCost_nonneg _ _ _ (rate_nonneg _ _ _))).trans ?_
  refine le_trans (b := rootCost k (r+1) d α C J * Real.exp (-(16*α)*L)) ?_
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (show -(16*α) ≤ -α by linarith)
        (Nat.cast_nonneg L))) (rootCost_nonneg c))
  unfold rootCost
  ring_nf
  exact le_rfl

end KSVacuum.Haar.Forest.Rect.Mesh
