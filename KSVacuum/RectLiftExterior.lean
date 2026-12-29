import KSVacuum.RectLiftMotion

/-!
# The reconstructed stationary links retain exponential exterior control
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
variable (a b' : Fin 3) (d₀ : Edge N M T)
variable {V₀ V₁ : Edge n m l → GroupQ} {u₀ u₁ : P.Scalar → ℝ} {S : ℕ}

def exteriorLoss (w : Window k) (α A γ J B : ℝ) :=
  |2 * classicalBound w α A γ J 1 * relaxation w α A γ J B|

theorem exteriorLoss_nonneg (w : Window k) (α A γ J B : ℝ) :
    0 ≤ exteriorLoss w α A γ J B := abs_nonneg _

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ

theorem lift_exterior
    (h₀ : Curvature V₀ (curvatureLimit w α A γ J B/2))
    (h₁ : Curvature V₁ (curvatureLimit w α A γ J B/2))
    (hV : Agree (P.parentCell x) (S+10) V₀ V₁)
    (e : Edge N M T) (he : Near 1 x e.1) :
    dist (P.saddleField w α A γ J B D G σ V₀ e) (P.saddleField w α A γ J B D G σ V₁ e) ≤
      motion w * (exteriorLoss w α A γ J B * Real.exp (-influenceRate w α A γ J B*S)) := by
  have a := P.compress (t := 1) he (by have := P.east.large; omega)
  have u := half_le_self (curvatureLimit_pos bB w α A γ J).le
  refine P.fields_motion_local w (h₀.mono (parent_half w (α := α) (A := A) (γ := γ)
    (J := J) (B := B) le_rfl))
    (P.saddle_core V₀ w s₀ p lγ t hσ q₁ q₂ grid hc cells bB h₀ size u)
    (P.saddle_core V₁ w s₀ p lγ t hσ q₁ q₂ grid hc cells bB h₁ size u) e
    (hV.move a (by omega)) (mul_nonneg (exteriorLoss_nonneg ..) (Real.exp_pos _).le) ?_
  intro i hi
  have n₀ := hV.move (a.trans hi) (R := S) (by omega)
  have q := P.classical_exterior V₀ w s₀ p lγ t hσ q₁ q₂ grid hc cells bB h₀ i size u V₁ h₁ n₀
  refine q.trans ?_
  rw [mul_right_comm (2 * classicalBound w α A γ J 1)]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le

end KSVacuum.Haar.Forest.Rect.Mesh
