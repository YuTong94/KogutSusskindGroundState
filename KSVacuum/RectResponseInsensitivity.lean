import KSVacuum.RectResponseWell

/-!
# Exponential exterior estimates for classical and corrected stationary points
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
variable (W : Edge n m l → GroupQ) (b₁ : Curvature W δ) {S : ℕ} (o : Agree (P.location i) S V W)

include s₀ p lγ cells bB b₀ size small t q₁ q₂ grid hc

include P in
theorem influence_positive : 0 < influenceRate w α A γ J B := by
  have u := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  exact half_pos u.localized.range.1

include b₁ o

include hσ in
theorem classical_exterior :
    |P.stationaryAt w α A γ J B (P.classical w D G σ V) i -
      P.stationaryAt w α A γ J B (P.classical w D G σ W) i| ≤
      2 * classicalBound w α A γ J 1 * Real.exp (-influenceRate w α A γ J B*S) *
        relaxation w α A γ J B := by
  have v₀ := P.classical_well V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size small
  have w₀ := P.classical_well W w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₁ size small
  have s := small.trans (curvatureLimit_le _ _ _ _ _ _)
  exact (P.classical_decay s₀ p cells lγ (jetBound w 1) hσ).minimum
    (b₀.mono s) (b₁.mono s) (lt_min p lγ) o (below_core ..) v₀ w₀

theorem effective_exterior (e : z ≠ 0) (dz : |z| ≤ zLimit w α A γ J B) :
    |P.stationaryAt w α A γ J B (P.effective w D G z V) i -
      P.stationaryAt w α A γ J B (P.effective w D G z W) i| ≤
      2 * actionBound w 1 α A γ J * Real.exp (-influenceRate w α A γ J B*S) *
        relaxation w α A γ J B := by
  have v₀ := P.effective_well V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small e dz
  have w₀ := P.effective_well W w s₀ p lγ t q₁ q₂ grid hc cells bB b₁ size small e dz
  have s := small.trans (curvatureLimit_le _ _ _ _ _ _)
  exact (P.effective_decay s₀ p cells lγ (jetBound w 1) (small_bills bB dz).1 e).minimum
    (b₀.mono s) (b₁.mono s) (lt_min p lγ) o (below_core ..) v₀ w₀

end KSVacuum.Haar.Forest.Rect.Mesh
