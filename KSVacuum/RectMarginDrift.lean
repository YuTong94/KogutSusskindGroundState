import KSVacuum.RectMarginInner

/-!
# The displacement from the classical to the full stationary point is linear in the spacing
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
variable (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
open Linearized
open Jets
variable (f₀ : Edge N M T) (X₁ : Edge n m l → Color)
variable (hz : z ≠ 0) (dz : |z| ≤ zLimit w α A γ J B)

def driftCost (w : Window k) (α A γ J B : ℝ) :=
  |relaxation w α A γ J B * forceBound w α A|

theorem driftCost_nonneg (w : Window k) (α A γ J B : ℝ) :
    0 ≤ driftCost w α A γ J B := abs_nonneg _

include s₀ p lγ cells bB size t q₁ q₂ grid hc b₀ small

include hσ in
theorem saddle_half :
    ‖P.saddle w α A γ J B D G σ V‖ ≤ w.core/2 := by
  have u := P.classical_well V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size small
  exact u.half.trans (div_le_div_of_nonneg_right (below_core ..) zero_le_two)

include hz dz in
theorem saddle_drift :
    ‖P.stationaryAt w α A γ J B (P.effective w D G z V) - P.saddle w α A γ J B D G 1 V‖ ≤ driftCost w α A γ J B * |z| := by
  have u := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  have v₀ := P.effective_well V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small hz dz
  have e₀ := P.force_error s₀ p cells lγ (b₀.mono (small.trans (curvatureLimit_le ..)))
    (u.half.trans ((half_le_self u.family.radius).trans (below_core ..))) (small_bills bB dz).1 hz
  refine (v₀.movement u e₀).trans ?_
  rw [mul_comm |z|,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)

end KSVacuum.Haar.Forest.Rect.Mesh
