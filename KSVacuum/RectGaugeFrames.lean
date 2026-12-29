import KSVacuum.RectGaugeComparison

/-!
# The lower bound for each rotated flat comparison matrix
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
  (r : P.FrameCheck w D G σ R ε V T₀)

def loss (k : ℕ) (R ε : ℝ) := windowCount (multiplicity k*8) R 3 * (9*ε)

include s₀ p lγ q₁ q₂ grid hc cells bB

theorem test_lower (i : P.Scalar) (σ : ℝ) :
    Lower (P.testMatrix w D G σ T₀ i) (2*Linearized.gapConstant k B) :=
  lower_pull (P.colourFrame (T₀ i)) (P.classical_smooth s₀ p cells lγ w (trivial_regular w)
    (P.in_cube w (u := 0) (by simpa using w.core_pos.le)) σ 2) (P.orthogonal (T₀ i))
    (P.flat_lower s₀ p lγ w q₁ q₂ grid hc cells bB σ)

def frames {M₀ : Mat P.Scalar} (a : Schur (M₀ - matrix (P.classical w D G σ V) 0) E) :
    Frames P.scalarGrid R (2*Linearized.gapConstant k B) (E + loss k R ε) M₀ P.Scalar :=
  Coordinates.compare P.scalar_volume (by positivity : 0 ≤ 9*ε)
    (P.on_windows V w s₀ p cells lγ t b T₀ e₀ r)
    (fun i => P.test_lower w s₀ p lγ T₀ q₁ q₂ grid hc cells bB i σ) a

def classicalFrames :
    Frames P.scalarGrid R (2*Linearized.gapConstant k B) (0 + loss k R ε)
      (matrix (P.classical w D G σ V) 0) P.Scalar :=
  P.frames V w s₀ p lγ t b T₀ e₀ q₁ q₂ grid hc cells bB r (by
    rw [sub_self]
    exact ⟨fun _ => by simp,fun _ => by simp⟩)

end KSVacuum.Haar.Forest.Rect.Mesh
