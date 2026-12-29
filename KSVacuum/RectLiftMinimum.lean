import KSVacuum.RectLiftCompetitor

/-!
# Stationary derivatives minimize the positive cell form at their prescribed block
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
variable {W₁ : ℝ → Edge N M T → GroupQ} {Z : Edge N M T → ℍ} (h : Tangent W₁ Z)
include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ

include h in
theorem least_tangent :
    leading D (P.linearLift w α A γ J B D G σ (colourField (Linearized.read P Z))) ≤ leading D Z := by
  have m := block_tangent h P
  refine le_of_tendsto_of_tendsto
    (Series.energy_limit (P.stationary_tangent w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size m) s₀ p cells lγ σ)
    (Series.energy_limit h s₀ p cells lγ σ) ?_
  have a := allowance_pos (free_pos bB w α A γ J) (angleCost k)
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [h.small w.child_pos,m.small (curvatureLimit_pos bB w α A γ J),
    h.small a] with r ht hu hv
  exact mul_le_mul_of_nonneg_left
    (P.saddle_le (W₁ r) w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size ht hu
      ((P.competitor_norm (W₁ r) hv).trans (allowance_bound a.le le_rfl))) (sq_nonneg _)

theorem linearLift_minimum (X₁ : Edge n m l → Color)
    (skew : ∀ e, (Z e).re = 0) (compatible : Linearized.read P Z = imaginary X₁) :
    leading D (P.linearLift w α A γ J B D G σ X₁) ≤ leading D Z := by
  have i := P.least_tangent w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size (exponential_tangent (colourField Z))
  rwa [imaginary_colourField Z skew,compatible,colourField_imaginary] at i

end KSVacuum.Haar.Forest.Rect.Mesh
