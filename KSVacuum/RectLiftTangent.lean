import KSVacuum.RectLiftFields

/-!
# The derivative of the stationary chart is an exact lift for the full linear block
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
  (s : P.Star) (e : P.Residual) (j : Fin 6)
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
open Linearized
open Jets
variable (f₀ : Edge N M T) (X₁ : Edge n m l → Color)
variable {W : ℝ → Edge n m l → GroupQ} {A₀ : Edge n m l → ℍ}
  (a : Tangent W A₀)

def linearLift (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries) (σ : ℝ)
    (X : Edge n m l → Color) (e : Edge N M T) :=
  fderiv ℝ (P.liftLink w α A γ J B D G σ 1 e) 0 X

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ

include a in
theorem stationary_tangent :
    Tangent (fun t => P.saddleField w α A γ J B D G σ (W t))
      (P.linearLift w α A γ J B D G σ (colourField A₀)) := by
  refine ⟨by rw [a.at_zero,P.saddle_one w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size],fun e => ?_⟩
  have h := P.stationary_fields 1 w s₀ p lγ t hσ q₁ q₂ grid hc cells bB
    (trivial n m l) size (half_pos (curvatureLimit_pos bB w α A γ J)).le
    (X₀ := 0) (by rw [norm_zero]; exact (chartRadius_pos bB w α A γ J).le) e 1
  have d := (h.smooth.differentiableAt (by norm_num)).hasFDerivAt
  apply (d.comp_hasDerivAt_of_eq 0 a.angles (by rw [a.at_zero,angles_one])).congr_of_eventuallyEq
  filter_upwards [a.recovered] with t ht
  simp only [Function.comp_apply,liftLink,ht]

include a in
theorem read_linearLift :
    Linearized.read P (P.linearLift w α A γ J B D G σ (colourField A₀)) = A₀ := by
  apply Tangent.eq_of_near (block_tangent (P.stationary_tangent w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size a) P) a
  filter_upwards [a.small (curvatureLimit_pos bB w α A γ J)] with t₀ ht
  exact P.saddle_block (W t₀) w s₀ p lγ t hσ q₁ q₂ grid hc cells bB ht size le_rfl

theorem linearLift_constraint (Z : Edge n m l → Color) :
    Linearized.read P (P.linearLift w α A γ J B D G σ Z) = imaginary Z := by
  simpa only [colourField_imaginary] using
    P.read_linearLift w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size (exponential_tangent Z)

end KSVacuum.Haar.Forest.Rect.Mesh
