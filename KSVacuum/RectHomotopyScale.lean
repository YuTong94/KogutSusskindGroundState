import KSVacuum.RectHomotopyTransition
import KSVacuum.RectHomotopyFlat

/-!
# The scaled quadratic coefficient at each parent is exactly its own next response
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

include step

omit [NeZero l] [NeZero T] in
theorem GridStep.output : Nonempty (Responses g₁ f₁ c) :=
  Exhaustion.Energy.Flow.responses step.cover step.input.aspect

omit [NeZero l] [NeZero T] in
theorem GridStep.assignment :
    Assignment D₁ (rateOf β) (matrixPrice B β) (8192*B) :=
  D₁.assignment step.cover step.input.aspect step.input.scale_bound step.input.rate step.test

theorem GridStep.linear (q : LeastLift P D Z R₁) :
    (k:ℝ) * P.parentQuadratic D R₁ v = childQuadratic D₁ (imaginary Z) v := by
  have a := step.input.grids.count
  subst T
  let : NeZero k := ⟨by have := P.east.large; omega⟩
  let : NeZero (X*Y) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have h := step.input
  exact P.assigned_quadratic R₁ h.grids.east h.grids.north h.grids.time v D h.cover
    D₁ step.cover h.grids.child step.quotient step.east step.north
    (dvd_mul_right X Y) (dvd_mul_left Y X) h.aspect h.scale_bound h.rate Z q

include s₀ p t room

theorem GridStep.quadratic (D : Responses g f c) :
    Tendsto (fun h : ℝ => (k:ℝ) * (h⁻¹^2 *
      P.parentValue w α A (rateOf β) (matrixPrice B β) B D G (exponential Z h) v))
      (𝓝[≠] 0) (𝓝 (childQuadratic D₁ (imaginary Z) v)) := by
  have a := step.input
  have u := P.least_linearLift w s₀ p (a.exponent P) t a.grids.child.east.toRepeats
    a.grids.child.north.toRepeats a.cover a.aspect (a.assignment P D) a.rate.positive room Z
  rw [← step.linear P v Z D₁ _ u]
  exact (P.parent_quadratic v w s₀ p (a.exponent P) t a.grids.child.east.toRepeats
    a.grids.child.north.toRepeats a.cover a.aspect (a.assignment P D)
    a.rate.positive room Z).const_mul (k:ℝ)

end KSVacuum.Haar.Forest.Rect.Mesh
