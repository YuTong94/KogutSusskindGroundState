import KSVacuum.RectBlockExponential

/-!
# The stationary reconstruction is a genuine lift of the parent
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

def saddle (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries) (σ : ℝ)
    (V : Edge n m l → GroupQ) :=
  P.stationaryAt w α A γ J B (P.classical w D G σ V)

def saddleField (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries) (σ : ℝ)
    (V : Edge n m l → GroupQ) :=
  P.fields w V (P.bundle (P.saddle w α A γ J B D G σ V))

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ

theorem saddle_zero : P.saddle w α A γ J B D G σ 1 = 0 := by
  have y := P.classical_well 1 w s₀ p lγ t hσ q₁ q₂ grid hc cells bB (trivial n m l) size
    (curvatureLimit_pos bB w α A γ J).le
  exact (y.identify (mem_closedBall_self (free_pos bB w α A γ J).le)
    (P.flat_force s₀ p lγ w cells σ)).symm

theorem saddle_one : P.saddleField w α A γ J B D G σ 1 = 1 := by
  rw [saddleField,P.saddle_zero w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size,map_zero,P.fields_one]

include b₀ small

theorem saddle_core : ‖P.saddle w α A γ J B D G σ V‖ ≤ w.core := by
  have y := P.classical_well V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size small
  exact y.half.trans ((half_le_self y.family.radius).trans (below_core ..))

theorem saddle_block : P.block (P.saddleField w α A γ J B D G σ V) = V := by
  have h := P.saddle_core V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size small
  exact P.fields_block V w (b₀.mono (small.trans (curvatureLimit_le ..))) (P.in_cube w h)

end KSVacuum.Haar.Forest.Rect.Mesh
