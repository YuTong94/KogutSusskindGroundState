import KSVacuum.RectResponseMinimum

/-!
# Stationary families for the two actual rectangular fiber energies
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

def stationaryAt (w : Window k) (α A γ J B : ℝ) (E : (P.Scalar → ℝ) → ℝ) :=
  Coordinates.point (freeRadius w α A γ J B) E

def relaxation (w : Window k) (α A γ J B : ℝ) :=
  sensitivity (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J) (multiplicity k*8) 3

def influenceRate (w : Window k) (α A γ J B : ℝ) :=
  decay (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)/2

include s₀ p lγ cells bB b₀ size small t q₁ q₂ grid hc

include hσ in
theorem classical_well : Well P.scalarGrid (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) (variationBound w α A γ J) 3
      (P.classical w D G σ V) := by
  obtain ⟨x,h⟩ := P.minimum_classical V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size small
  rw [h.eq_point] at h
  refine ⟨P.classical_family V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size small,?_,h⟩
  intro y hy
  rw [mem_closedBall,dist_zero_right] at hy
  exact (P.classical_decay s₀ p cells lγ (jetBound w 2) hσ).smooth
    (b₀.mono (small.trans (curvatureLimit_le _ _ _ _ _ _))) (hy.trans (below_core ..))

theorem effective_well (e : z ≠ 0) (dz : |z| ≤ zLimit w α A γ J B) : Well P.scalarGrid (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) (variationBound w α A γ J) 3
      (P.effective w D G z V) := by
  obtain ⟨x,h⟩ := P.minimum_effective V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small e dz
  rw [h.eq_point] at h
  refine ⟨P.effective_family V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small e dz,?_,h⟩
  intro y hy
  rw [mem_closedBall,dist_zero_right] at hy
  exact (P.effective_decay s₀ p cells lγ (jetBound w 2) (small_bills bB dz).1 e).smooth
    (b₀.mono (small.trans (curvatureLimit_le _ _ _ _ _ _))) (hy.trans (below_core ..))

end KSVacuum.Haar.Forest.Rect.Mesh
