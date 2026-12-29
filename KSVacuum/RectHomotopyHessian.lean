import KSVacuum.RectHomotopyScale
import KSVacuum.RectHomotopyTaylor
import KSVacuum.VarianceSymmetryRescale
import KSVacuum.RectJetLine

/-!
# The second Fréchet derivative of the extracted parent tensor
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
open Linearized
variable (Z : Edge n m l → Color) (h : ℝ)
open Uneven Uneven.Slab Uneven.Slab.Elliptic
variable [NeZero X] [NeZero Y]
  {g₁ f₁ : AxisMap r} (step : P.GridStep g f g₁ f₁ X Y c B β)
  (D₁ : Responses g₁ f₁ c) (R₁ : Edge N M T → ℍ)
  (room : FitsWindow n m l (depthAt w α A (rateOf β) (matrixPrice B β) B))

include s₀ p lγ cells bB size t q₁ q₂ grid hc in
omit [NeZero X] [NeZero Y] in
theorem classical_hessian :
    iteratedFDeriv ℝ 2 (P.orderChart w α A γ J B D G 0 (root v)) 0 (fun _ => Z) =
      2 * P.parentQuadratic D (P.linearLift w α A γ J B D G 0 Z) v := by
  let F := P.orderChart w α A γ J B D G 0 (root v)
  have h : ContDiffAt ℝ 2 F 0 :=
    (P.classical_cost w s₀ p lγ t q₁ q₂ grid hc cells bB size (root v) 0
      (by rw [norm_zero]; exact chartRadius_pos bB w α A γ J)).smooth.of_le (by simp)
  have e (u : ℝ) : F (u • Z) = P.parentValue w α A γ J B D G (exponential Z u) v := by
    have i : shiftedParent 1 (u • Z) = exponential Z u := by
      funext a
      simp [shiftedParent,Linearized.exponential]
    simp only [F,orderChart,parentOrder,root_projects,i]
  have a : F 0 = 0 := by
    simpa only [F,orderChart,parentOrder,root_projects,shifted_zero] using
      P.parent_flat v w s₀ p lγ t q₁ q₂ grid hc cells bB size
  have u : HasDerivAt (fun r : ℝ => F (r • Z)) 0 0 := by
    simp only [e]
    exact P.parent_zero_rate v w s₀ p lγ t q₁ q₂ grid hc cells bB size Z
  have b := P.parent_quadratic v w s₀ p lγ t q₁ q₂ grid hc cells bB size Z
  simp only [← e] at b
  rw [iteratedFDeriv_two_apply]
  exact (hessian_limit h Z a u b).2

include step s₀ p t room

theorem GridStep.hessian (D : Responses g f c) :
    (k:ℝ) * iteratedFDeriv ℝ 2
      (P.orderChart w α A (rateOf β) (matrixPrice B β) B D G 0 (root v)) 0 (fun _ => Z) / 2 =
      childQuadratic D₁ (imaginary Z) v := by
  have a := step.input
  have u := P.least_linearLift w s₀ p (a.exponent P) t a.grids.child.east.toRepeats
    a.grids.child.north.toRepeats a.cover a.aspect (a.assignment P D) a.rate.positive room Z
  rw [← step.linear P v Z D₁ _ u,
    P.classical_hessian v w s₀ p (a.exponent P) t a.grids.child.east.toRepeats
    a.grids.child.north.toRepeats a.cover a.aspect (a.assignment P D) a.rate.positive room Z]
  ring

theorem GridStep.gap_identity (D : Responses g f c) (L : ℕ) :
    P.quadraticGap w α A (rateOf β) (matrixPrice B β) B D G L D₁ (root v) V =
      childQuadratic D₁ (imaginary (boxAngles n m l (root v) L V)) v -
        rootQuadratic D₁ (root v) V := by
  rw [quadraticGap,P.rescaled_quadratic_equal,step.hessian P v w s₀ p t _ D₁ room D]

end KSVacuum.Haar.Forest.Rect.Mesh
