import KSVacuum.RectResponseMovement
import KSVacuum.HessianChartEquivariant

/-!
# The classical stationary energy on the rotated half cube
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

theorem colour_norm : ‖P.colourFrame H u‖ ≤ 2 * ‖u‖ := by
  rw [← P.bundle_norm (P.colourFrame H u),P.bundle_colour]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * ‖u‖)).mpr
  intro e
  apply (turn_norm _ _).trans
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (P.bundle u) e).trans_eq (P.bundle_norm u))
    zero_le_two

omit [NeZero n] [NeZero m] [NeZero l] in
theorem reverse_frame :
    changeFrame (changeFrame V H) (fun x => (H x)⁻¹) = V := by
  funext e
  simp [changeFrame,mul_assoc]

include s₀ p a₀ lγ t b in
theorem rotate_half (σ : ℝ) (h : R ≤ w.core) (a : ‖u‖ ≤ R/2) :
    P.colourFrame H u ∈ closedBall 0 R ∧
    P.classical w D G σ (changeFrame V H) (P.colourFrame H u) = P.classical w D G σ V u := by
  constructor
  · rw [mem_closedBall,dist_zero_right]
    exact (P.colour_norm H u).trans (by linarith)
  have y : ‖P.bundle u‖ < w.free/2 := by
    rw [P.bundle_norm]
    linarith [w.core_lt]
  simp only [classical,Function.comp_apply,fiberEnergy,P.bundle_colour,
    P.fields_frame H V w (P.bundle u) b y,classical_frame _ _ s₀ p t a₀ lγ]

end KSVacuum.Haar.Forest.Rect.Mesh
