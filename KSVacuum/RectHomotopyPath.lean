import KSVacuum.MinimumPathFormula
import KSVacuum.RectBulkPolynomial

/-!
# The full stationary path from the assigned quadratic form to the classical energy
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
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
open Real
open Jets
variable {ε C C₀ D₀ : ℝ}

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
open MinimumPath

def quadraticFiber (w : Window k) (D : Responses g f c) (V : Edge n m l → GroupQ)
    (u : P.Scalar → ℝ) := classicalPart D (P.fields w V (P.bundle u))

def higherFiber (w : Window k) (G : Entries) (V : Edge n m l → GroupQ)
    (u : P.Scalar → ℝ) := higher G (P.fields w V (P.bundle u))

def stationaryPath (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (s : ℝ) :=
  P.saddle w α A γ J B D G s V

theorem classical_split :
    P.classical w D G σ V u = P.quadraticFiber w D V u + σ*P.higherFiber w G V u := rfl

theorem classical_zero :
    P.classical w D G 0 V = P.quadraticFiber w D V := by
  ext u
  rw [P.classical_split V w u,zero_mul,add_zero]

include s₀ p lγ cells bB b₀ small q₁ q₂ t grid hc size

theorem minimizing_path :
    MinimumPath.Path (closedBall 0 (freeRadius w α A γ J B))
      (P.quadraticFiber w D V) (P.higherFiber w G V) (P.stationaryPath w α A γ J B D G V) := by
  have y (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :=
    P.classical_well V w s₀ p lγ t (σ := r) (by rw [abs_of_nonneg hr.1]; exact hr.2)
      q₁ q₂ grid hc cells bB b₀ size small
  refine ⟨isCompact_closedBall ..,?_,?_,fun r hr => (y r hr).basin.mem,
    fun r hr _ hu => (y r hr).least hu,fun r hr _ hu h => (y r hr).rigid hu h⟩
  · rw [← P.classical_zero (G := G) V w]
    exact fun u hu => ((y 0 (Set.left_mem_Icc.mpr zero_le_one)).smooth u hu).continuousAt.continuousWithinAt
  intro u hu
  have z := P.higher_decay s₀ p (jetBound w 1)
  have b := b₀.mono (small.trans (curvatureLimit_le ..))
  exact (z.smooth b ((mem_closedBall_zero_iff.mp hu).trans (below_core ..))).continuousAt.continuousWithinAt

theorem stationary_value :
    P.leadingValue w α A γ J B D G V =
      classicalPart D (P.saddleField w α A γ J B D G 0 V) +
      ∫ s in (0:ℝ)..1, higher G (P.saddleField w α A γ J B D G s V) :=
  (P.minimizing_path V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small).formula

end KSVacuum.Haar.Forest.Rect.Mesh
