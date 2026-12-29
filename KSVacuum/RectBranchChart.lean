import KSVacuum.RectBranchBounds
import KSVacuum.HessianChartStationaryJet

/-!
# A uniform neighborhood of the parent chart, including its boundary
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
variable (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
variable {X₀ : Edge n m l → Color}
variable (strict : δ < curvatureLimit w α A γ J B)

def chartRadius (w : Window k) (α A γ J B : ℝ) :=
  min (w.parentRadius/2) (curvatureLimit w α A γ J B/48)

include bB in
theorem chartRadius_pos (w : Window k) (α A γ J : ℝ) :
    0 < chartRadius w α A γ J B :=
  lt_min (half_pos w.radius_pos) (div_pos (curvatureLimit_pos bB w α A γ J) (by norm_num))

theorem chartRadius_lt (w : Window k) (α A γ J B : ℝ) :
    chartRadius w α A γ J B < w.parentRadius :=
  (min_le_left _ _).trans_lt (half_lt_self w.radius_pos)

variable (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)

include bB b₀ sδ hX in
theorem chart_admission :
    ∀ᶠ Y in 𝓝 X₀, Curvature (shiftedParent V Y) (curvatureLimit w α A γ J B) := by
  have g₀ := curvatureLimit_pos bB w α A γ J
  have o : X₀ ∈ ball 0 (curvatureLimit w α A γ J B/24) := by
    rw [mem_ball,dist_zero_right]
    linarith only [hX.trans (min_le_right _ _),g₀]
  filter_upwards [isOpen_ball.mem_nhds o] with Y b
  rw [mem_ball,dist_zero_right] at b
  exact (nearby_curvature b₀ (show 0 ≤ 3*‖Y‖ by positivity)
    (shifted_dist (X := Y))).mono (by linarith only [sδ,b])

include sδ in
theorem parent_half : δ ≤ w.parent/2 :=
  sδ.trans (div_le_div_of_nonneg_right (curvatureLimit_le ..) zero_le_two)

end KSVacuum.Haar.Forest.Rect.Mesh
