import KSVacuum.RootedJetPureGauge
import KSVacuum.RootedJetResponse
import KSVacuum.VarianceSymmetryHomotopy

/-!
# The linear response in a pure gauge direction is the gradient of the lifted frame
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
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
variable {j : ℕ} {F : Coefficient r} {R₀ : Energy.Lattice → Series.Slot → Series.Slot → ℝ}
  (pA : 0 ≤ A) (symm : SlotSymmetry G) (gs : LowerSymmetry G)
  (per : RepeatingOutputs N M T G)
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
open Linearized Uneven.Slab.Elliptic
open PeriodicGrid
variable (Z : Edge n m l → Color)

include p lγ q₁ q₂ grid hc cells bB size pA

theorem response_gradient :
    PreservesGradients (P.responseLift w α A γ J B D) := by
  intro φ e
  let ψ := fun x => φ (P.parentCell (P.forest.root x))
  have u : ∀ x, (ψ x).re = 0 := fun x => e _
  refine ⟨ψ,u,?_⟩
  have a := P.stationary_tangent w (absent_admissible α pA) p lγ absent_symmetric
    (σ := 0) (by norm_num) q₁ q₂ grid hc cells bB size (gradient_path e)
  apply a.eq_of_near (gradient_path u)
  refine Eventually.of_forall fun t => ?_
  have y := P.saddleField_frame (gaugePath φ t) 1 w (absent_admissible α pA)
    p lγ absent_symmetric q₁ q₂ grid hc cells bB (trivial n m l) size
    (curvatureLimit_pos bB w α A γ J).le 0 (by norm_num)
  rw [P.saddle_one w (absent_admissible α pA) p lγ absent_symmetric (by norm_num)
    q₁ q₂ grid hc cells bB size] at y
  exact y

end KSVacuum.Haar.Forest.Rect.Mesh
