import KSVacuum.VarianceRootOrigin
import KSVacuum.VarianceRootChart

/-!
# The first two physical coefficients and the exact sign of each determinant contribution
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (e : P.Residual) (j : Fin 6)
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
open Real
open Perturbed.Variance
open Perturbed.Variance.Roots

attribute [local irreducible] freeRadius rowCost eleven rawPrice curvatureLimit

def saddleHessian (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) :=
  Coordinates.matrix (P.classical w D G 1 V) (P.saddle w α A γ J B D G 1 V)

theorem first_value :
    P.bulkCoefficient w α A γ J B D G V 0 = P.bulkInputs w α A γ J B D G V 0 0 := by
  simp [bulkCoefficient,initial]

theorem second_value :
    let U := P.bulkInputs w α A γ J B D G V
    P.bulkCoefficient w α A γ J B D G V 1 =
      U 1 0 + (lap (U 0) 0 - Perturbed.Variance.join (U 0) (U 0) 0)/2 := by
  let U := P.bulkInputs w α A γ J B D G V
  have e := part_one U U 0
  simp only [Perturbed.Variance.Roots.part,all_roots] at e
  exact e

include s₀ p lγ cells bB b₀ small q₁ q₂ t grid hc size

theorem first_coefficient :
    let y := P.saddle w α A γ J B D G 1 V
    P.bulkCoefficient w α A γ J B D G V 0 =
      P.interaction G V w 1 y - P.logJac V w y +
        halfTrace (I := P.Residual) (P.saddleHessian w α A γ J B D G V) := by
  have q := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  have a := free_pos bB w α A γ J
  have e := cube_limit w α A γ J B
  have y := lt_min p lγ
  have l : ∀ z ∈ closedBall 0 (freeRadius w α A γ J B),
      Spatial P.scalarGrid (min α γ) 11 (eleven w α A γ J) z (P.classical w D G 1 V) :=
    fun _ => P.leading_orders V w s₀ p lγ cells b₀ small
  rw [P.first_value V w]
  exact first_input q a e y l (P.lowerTerms G V w)

theorem second_coefficient :
    let y := P.saddle w α A γ J B D G 1 V
    let U := P.bulkInputs w α A γ J B D G V
    P.bulkCoefficient w α A γ J B D G V 1 =
      P.interaction G V w 2 y + (lap (U 0) 0 - Perturbed.Variance.join (U 0) (U 0) 0)/2 := by
  have q := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  have a := free_pos bB w α A γ J
  have e := cube_limit w α A γ J B
  have l : ∀ z ∈ closedBall 0 (freeRadius w α A γ J B),
      Spatial P.scalarGrid (min α γ) 11 (eleven w α A γ J) z (P.classical w D G 1 V) :=
    fun _ => P.leading_orders V w s₀ p lγ cells b₀ small
  have r := P.second_value (α := α) (A := A) (γ := γ) (J := J) (B := B)
    (D := D) (G := G) V w
  apply r.trans
  exact congrArg (fun x => x + _) (higher_input q a e l (P.lowerTerms G V w) 1 (by decide))

theorem first_raw_root (i : P.RawRoot) :
    P.bulkRootCoefficient w α A γ J B D G V (.inl i) 0 =
      P.rawTerm w G V i 0 (P.saddle w α A γ J B D G 1 V) := by
  have q := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  rw [bulkRootCoefficient,part_zero]
  exact pull_raw q (free_pos bB w α A γ J) (cube_limit ..) (W := P.rawTerm w G V) i 0

theorem first_chart_root (i : P.Residual) :
    P.bulkRootCoefficient w α A γ J B D G V (.inr i) 0 =
      diagBlock (freeRadius w α A γ J B) (P.classical w D G 1 V) i 0 := by
  have q := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  rw [bulkRootCoefficient,part_zero]
  exact pull_zero q (free_pos bB w α A γ J) (cube_limit ..)
    (W := P.rawTerm w G V) (.inr i) 0

end KSVacuum.Haar.Forest.Rect.Mesh
