import KSVacuum.VarianceRootLabelledGreen
import KSVacuum.VarianceRootLabelledStationary

/-!
# Fixed-exponent jets of the physical saddle at every point of the classical homotopy
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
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
open Real
open Perturbed.Variance
open Perturbed.Variance.Roots
variable {F : Entries} {o : ℕ}
open Jets
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
variable {τ : ℝ} (slow : α ≤ flatExponent w γ J B) (pτ : 0 < τ) (margin₀ : τ < 6*α)

def flatSaddlePrice (w : Window k) (α A γ J B τ : ℝ) (r : ℕ) :=
  Roots.graphPrice 8 (multiplicity k) 9 (6*α-τ) (flatForcePrice w α A γ J r)
    (greenPrice k B) 3 r

include p lγ in
theorem flatForce_nonneg (w : Window k) (A J : ℝ) (r : ℕ) :
    0 ≤ flatForcePrice w α A γ J r := by
  have m := lt_min p lγ
  have u : 0 < 2*(16*min α γ - 2*(6*min α γ)) := by linarith
  exact mul_nonneg (flatClassicalPrice_nonneg ..)
    (mul_nonneg (by positivity) (price_nonneg (by norm_num) u 3))

include P p lγ bB margin₀ in
theorem flatSaddle_nonneg (w : Window k) (A J : ℝ) (r : ℕ) :
    0 ≤ flatSaddlePrice w α A γ J B τ r :=
  P.free_packed.graph_nonneg (flatForce_nonneg p lγ w A J r) (greenPrice_nonneg k bB)
    (sub_pos.mpr margin₀) 9 r

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ slow pτ margin₀

/-- Both the equation and the solution are the physical functions. The decay
threshold depends only on the prescribed quadratic tensor, the chart and gap. -/
theorem scalarSaddle_labelled (r : ℕ) :
    Positioned (Grid.torus n m l) parentSite P.location τ r
      (flatSaddlePrice w α A γ J B τ r) 0 (P.scalarSaddle w α A γ J B D G σ) := by
  have h := P.mixedForce_labelled w s₀ p cells lγ hσ r
  rw [min_eq_left (slow.trans (flatExponent_le ..))] at h
  have z := P.flat_green w s₀ p lγ q₁ q₂ grid hc cells bB σ slow
  rw [← P.mixedForce_jacobian w s₀ p cells lγ hσ] at z
  exact h.implicit_graph pτ margin₀ P.free_packed (parent_packed n m l)
    (flatForce_nonneg p lγ w A J r) z.price z.definite.det_pos.ne' z.inverse_bound
    (P.scalarSaddle_smooth w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size)
    (P.scalarSaddle_zero w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size)
    (P.scalarSaddle_equation w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size)

end KSVacuum.Haar.Forest.Rect.Mesh
