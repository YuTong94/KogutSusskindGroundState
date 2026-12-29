import KSVacuum.RectGaugeTransport
import KSVacuum.HessianChartComparison

/-!
# Using a different orthogonal transformation on each window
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

def testMatrix (w : Window k) (D : Responses g f c) (G : Entries) (σ : ℝ)
    (T₀ : P.Scalar → Vert n m l → GroupQ) (i : P.Scalar) :=
  matrix (P.classical w D G σ 1 ∘ P.colourFrame (T₀ i)) 0

def FrameCheck (w : Window k) (D : Responses g f c) (G : Entries) (σ R ε : ℝ)
    (V : Edge n m l → GroupQ) (T₀ : P.Scalar → Vert n m l → GroupQ) :=
  ∀ i j k, P.scalarGrid.d i j < R → P.scalarGrid.d i k < R →
    |matrix (P.classical w D G σ (changeFrame V (T₀ i))) 0 j k -
      matrix (P.classical w D G σ 1) 0 j k| ≤ ε

def ForceCheck (w : Window k) (D : Responses g f c) (G : Entries) (σ ε : ℝ)
    (V : Edge n m l → GroupQ) (T₀ : P.Scalar → Vert n m l → GroupQ) :=
  ∀ i j, P.location j = P.location i →
    |force (P.classical w D G σ (changeFrame V (T₀ i))) 0 j| ≤ ε

theorem scalar_volume :
    P.scalarGrid.Volume (multiplicity k*8) 3 :=
  (Grid.torus_volume n m l).pull P.code P.location_injective

theorem same_distance (i j a : P.Scalar) (h : P.location a = P.location j) :
    P.scalarGrid.d i a = P.scalarGrid.d i j := by
  change (Grid.torus n m l).d (P.location i) (P.location a) = (Grid.torus n m l).d (P.location i) (P.location j)
  rw [h]

include s₀ p a₀ lγ t b e₀

theorem on_windows (h : P.FrameCheck w D G σ R ε V T₀) :
    OnWindows P.scalarGrid R (9*ε) (matrix (P.classical w D G σ V) 0)
      (P.testMatrix w D G σ T₀) := by
  intro i j k a c
  exact P.matrix_local (T₀ i) V w s₀ p a₀ lγ t b j k σ e₀
    (fun u v q r => h i u v (by rw [P.same_distance i j u q]; exact a)
      (by rw [P.same_distance i k v r]; exact c))

theorem force_estimate (h : P.ForceCheck w D G σ ε V T₀) :
    ‖force (P.classical w D G σ V) 0‖ ≤ 3*ε := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact P.force_local (T₀ i) V w s₀ p a₀ lγ t b i σ e₀ (h i)

end KSVacuum.Haar.Forest.Rect.Mesh
