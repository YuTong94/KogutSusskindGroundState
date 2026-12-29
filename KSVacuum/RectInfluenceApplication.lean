import KSVacuum.RectInfluenceMarked

/-!
# Marked parent-derivative estimates for the classical and corrected minimizers
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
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

include s₀ p lγ cells bB b₀ size sδ t q₁ q₂ grid hc

include hσ in
theorem classical_marked (hr : 0 < r) :
    P.MarkedResponse r (influenceExponent (influenceRate w α A γ J B) r)
      (componentPrice |2 * classicalBound w α A γ J 1 * relaxation w α A γ J B|
        (chartRadius w α A γ J B) (influenceRate w α A γ J B) (minimizerCost w α A γ J B) r)
      (fun X => P.stationaryAt w α A γ J B (P.classical w D G σ (shiftedParent V X))) :=
  influence_marked (fun i => P.classical_influence V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ i size sδ) hr

theorem corrected_marked (e : z ≠ 0) (dz : |z| ≤ zLimit w α A γ J B) (hr : 0 < r) :
    P.MarkedResponse r (influenceExponent (influenceRate w α A γ J B) r)
      (componentPrice |2 * actionBound w 1 α A γ J * relaxation w α A γ J B|
        (chartRadius w α A γ J B) (influenceRate w α A γ J B) (correctedCost w α A γ J B) r)
      (fun X => P.stationaryAt w α A γ J B (P.effective w D G z (shiftedParent V X))) :=
  influence_marked (fun i => P.corrected_influence V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ i size sδ e dz) hr

end KSVacuum.Haar.Forest.Rect.Mesh
