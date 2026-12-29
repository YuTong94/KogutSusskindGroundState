import KSVacuum.RectForceLinear

/-!
# A common single-step threshold for force, comparison and stationarity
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
open TreeChart TreeChart.Series Hessian.Coordinates Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J K σ A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (a₀ : Assignment D γ J K) (lγ : 0 < γ) (t : ClassicalSymmetry G) (b : Curvature V w.parent)
  (u : P.Scalar → ℝ)
variable (hσ : |σ| ≤ 1) {L R ε : ℝ}
  (T₀ : P.Scalar → Vert n m l → GroupQ) (e₀ : 0 ≤ ε)
variable {B β z E : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ) (i : P.Scalar)
attribute [local irreducible] totalCost supplementCost trialWidth tolerance

def minPeriod (w : Window k) (α A γ J B : ℝ) := max 11 (depthAt w α A γ J B)

def smallRadius (w : Window k) (α A γ J B : ℝ) :=
  min (curvatureLimit w α A γ J B)
    (min (w.parent/2) (min w.core (allowance w.chartSize (2*(11:ℕ)))))

def scaleFactor (w : Window k) (α A γ J B : ℝ) :=
  |2 * sensitivity (2*min α γ) (Linearized.gapConstant k B)
    (rowCost w α A γ J) (multiplicity k*8) 3|

def displacementCost (w : Window k) (α A γ J B : ℝ) :=
  scaleFactor w α A γ J B * |forceSlope w α A γ J|

include bB in
theorem smallRadius_pos (w : Window k) (α A γ J : ℝ) : 0 < smallRadius w α A γ J B := by
  unfold smallRadius
  exact lt_min (curvatureLimit_pos bB w α A γ J) (lt_min (half_pos w.parent_pos)
    (lt_min w.core_pos (allowance_pos w.chartSize_pos _)))

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem FitsWindow.mono {S R : ℕ} (u : FitsWindow n m l S) (p : R ≤ S) : FitsWindow n m l R := by
  unfold FitsWindow at *
  omega

theorem displacementCost_nonneg (w : Window k) (α A γ J B : ℝ) :
    0 ≤ displacementCost w α A γ J B := mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem smallRadius_le (w : Window k) (α A γ J B : ℝ) :
    smallRadius w α A γ J B ≤ curvatureLimit w α A γ J B := min_le_left _ _

theorem smallRadius_parent (w : Window k) (α A γ J B : ℝ) :
    smallRadius w α A γ J B ≤ w.parent/2 := by
  unfold smallRadius
  exact (min_le_right _ _).trans (min_le_left _ _)

end KSVacuum.Haar.Forest.Rect.Mesh
