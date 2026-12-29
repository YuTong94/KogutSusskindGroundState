import KSVacuum.RectBranchCorrection
import KSVacuum.HessianChartTagBranch

/-!
# Uniform Fréchet estimates for the actual stationary maps at every fixed order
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

def minimizerCost (w : Window k) (α A γ J B : ℝ) (r : ℕ) :=
  stationaryCost r (relaxation w α A γ J B) (fun j => classicalBound w α A γ J (j+1))

def correctedCost (w : Window k) (α A γ J B : ℝ) (r : ℕ) :=
  stationaryCost r (relaxation w α A γ J B) (fun j => actionBound w (j+1) α A γ J)

include s₀ p lγ cells bB b₀ size strict t q₁ q₂ grid hc

include hσ in
theorem classical_derivatives (h : δ ≤ w.parent/2) (hr : 0 < r) :
    ‖iteratedFDeriv ℝ r (fun X => P.stationaryAt w α A γ J B (P.classical w D G σ (shiftedParent V X))) 0‖ ≤ minimizerCost w α A γ J B r ∧
    ‖iteratedFDeriv ℝ r (Coordinates.graph (freeRadius w α A γ J B) (fun X => P.classical w D G σ (shiftedParent V X))) 0‖ ≤
      minimizerCost w α A γ J B r := by
  have y := P.classical_neighborhood V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size strict
  have a := P.classical_branch V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size strict
  have v₀ := y.self_of_nhds.basin.mem
  rw [mem_closedBall,dist_zero_right] at v₀
  have g₀ : ‖(0 : Edge n m l → Color)‖ ≤ w.parentRadius := by
    rw [norm_zero]
    exact w.radius_pos.le
  exact a.uniform y (K := fun j => classicalBound w α A γ J (j+1))
    (fun j => P.force_classical w (jetBound w (j+1)) (b₀.mono h) (v₀.trans (below_core ..))
      g₀ s₀ p cells lγ hσ) hr

theorem corrected_derivatives (e : z ≠ 0) (dz : |z| ≤ zLimit w α A γ J B)
    (h : δ ≤ w.parent/2) (hr : 0 < r) :
    ‖iteratedFDeriv ℝ r (fun X => P.stationaryAt w α A γ J B (P.effective w D G z (shiftedParent V X))) 0‖ ≤ correctedCost w α A γ J B r ∧
    ‖iteratedFDeriv ℝ r (Coordinates.graph (freeRadius w α A γ J B) (fun X => P.effective w D G z (shiftedParent V X))) 0‖ ≤
      correctedCost w α A γ J B r := by
  have y := P.effective_neighborhood V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size strict e dz
  have a := P.effective_branch V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size strict e dz
  have v₀ := y.self_of_nhds.basin.mem
  rw [mem_closedBall,dist_zero_right] at v₀
  exact a.uniform y (K := fun j => actionBound w (j+1) α A γ J)
    (fun j => P.force_effective w (jetBound w (j+1)) (b₀.mono h) (v₀.trans (below_core ..))
      (X := 0) (by rw [norm_zero]; exact w.radius_pos) s₀ p cells lγ (small_bills bB dz).1 e) hr

end KSVacuum.Haar.Forest.Rect.Mesh
