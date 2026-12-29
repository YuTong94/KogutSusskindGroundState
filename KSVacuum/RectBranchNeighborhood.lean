import KSVacuum.RectBranchJoint

/-!
# Uniform parent neighborhoods carrying positive Hessians and a unique stationary point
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

include b₀ in
theorem shifted_eventually (s : δ < R) :
    ∀ᶠ X in 𝓝 (0 : Edge n m l → Color), Curvature (shiftedParent V X) R := by
  filter_upwards [ball_mem_nhds (0 : Edge n m l → Color)
    (show 0 < (R-δ)/12 by linarith)] with X hX
  rw [mem_ball,dist_zero_right] at hX
  exact (nearby_curvature b₀ (show 0 ≤ 3*‖X‖ by positivity)
    (shifted_dist (X := X))).mono (by linarith)

include s₀ p lγ cells bB b₀ size strict t q₁ q₂ grid hc

include hσ in
theorem classical_neighborhood :
    ∀ᶠ X₀ in 𝓝 (0 : Edge n m l → Color), Well P.scalarGrid (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) (variationBound w α A γ J) 3
      (P.classical w D G σ (shiftedParent V X₀)) := by
  filter_upwards [shifted_eventually V b₀ strict] with X₀ h
  exact P.classical_well (shiftedParent V X₀) w s₀ p lγ t hσ q₁ q₂ grid hc cells bB h size le_rfl

theorem effective_neighborhood (e : z ≠ 0) (dz : |z| ≤ zLimit w α A γ J B) :
    ∀ᶠ X₀ in 𝓝 (0 : Edge n m l → Color), Well P.scalarGrid (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) (variationBound w α A γ J) 3
      (P.effective w D G z (shiftedParent V X₀)) := by
  filter_upwards [shifted_eventually V b₀ strict] with X₀ h
  exact P.effective_well (shiftedParent V X₀) w s₀ p lγ t q₁ q₂ grid hc cells bB h size le_rfl e dz

end KSVacuum.Haar.Forest.Rect.Mesh
