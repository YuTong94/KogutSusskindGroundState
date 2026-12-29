import KSVacuum.RectInfluenceChanged

/-!
# The marked exterior bound at any input or output of the stationary tensors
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
variable (W : Edge n m l → GroupQ) (b₁ : Curvature W δ) {S : ℕ} (o : Agree (P.location i) S V W)
variable {Z : Finset (Vert n m l)} (z₀ : Z.Nonempty) (u₀ : Outside Z V W)

include s₀ p lγ cells bB b₀ size sδ t q₁ q₂ grid hc b₁ u₀

include hσ in
theorem classical_changes
    (hr : 0 < r) (j : Fin r → Label n m l) (a : Fin (r+1)) :
    Real.exp (influenceExponent (influenceRate w α A γ J B) r *
      distanceTo Z z₀ (withOutput (P.location i) j a)) *
      |linkEntry (fun X => P.stationaryAt w α A γ J B (P.classical w D G σ (shiftedParent V X)) i) j -
        linkEntry (fun X => P.stationaryAt w α A γ J B (P.classical w D G σ (shiftedParent W X)) i) j| ≤
    majorant (P.location i)
      (changedPrice |2 * classicalBound w α A γ J 1 * relaxation w α A γ J B|
        (chartRadius w α A γ J B) (influenceRate w α A γ J B) (minimizerCost w α A γ J B) r)
      (influenceExponent (influenceRate w α A γ J B) r/2) j := by
  have a₀ := P.classical_influence V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ i size sδ
  have a₁ := P.classical_influence W w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₁ i size sδ
  exact changed z₀ u₀ j a a₀ a₁ (fun _ o =>
    P.classical_exterior_derivatives V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ i size sδ W b₁ o r) hr

theorem corrected_changes (e : z ≠ 0) (dz : |z| ≤ zLimit w α A γ J B)
    (hr : 0 < r) (j : Fin r → Label n m l) (a : Fin (r+1)) :
    Real.exp (influenceExponent (influenceRate w α A γ J B) r *
      distanceTo Z z₀ (withOutput (P.location i) j a)) *
      |linkEntry (fun X => P.stationaryAt w α A γ J B (P.effective w D G z (shiftedParent V X)) i) j -
        linkEntry (fun X => P.stationaryAt w α A γ J B (P.effective w D G z (shiftedParent W X)) i) j| ≤
    majorant (P.location i)
      (changedPrice |2 * actionBound w 1 α A γ J * relaxation w α A γ J B|
        (chartRadius w α A γ J B) (influenceRate w α A γ J B) (correctedCost w α A γ J B) r)
      (influenceExponent (influenceRate w α A γ J B) r/2) j := by
  have a₀ := P.corrected_influence V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ i size sδ e dz
  have a₁ := P.corrected_influence W w s₀ p lγ t q₁ q₂ grid hc cells bB b₁ i size sδ e dz
  exact changed z₀ u₀ j a a₀ a₁ (fun _ o =>
    P.corrected_exterior_derivatives V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ i size sδ W b₁ o e dz r) hr

end KSVacuum.Haar.Forest.Rect.Mesh
