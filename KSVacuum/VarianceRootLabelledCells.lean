import KSVacuum.VarianceRootLabelledVertex
import KSVacuum.VarianceRootLabelledHomotopy

/-!
# The fixed exponent survives classical homotopy integration and gathering by cell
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
open MinimumPath

def flatLeadingPrice (w : Window k) (α A γ J B : ℝ) (r : ℕ) :=
  ((k:ℝ)+1)^3 * flatCellPrice w α A γ J B r

include s₀ p lγ cells bB size t q₁ q₂ grid hc slow

theorem flatPath_labelled (o : ℕ) :
    Labelled (Grid.torus n m l) parentSite (2*α) o
      (flatPathPrice w α A γ J B o) 0 (P.parentCell x) ∅
        (meanPath (P.pathFunction w α A γ J B D G 1 x) ∘ bundleParent n m l) := by
  have sm := (half_pos (curvatureLimit_pos bB w α A γ J)).le
  have ax : ‖(0 : Edge n m l → Color)‖ < chartRadius w α A γ J B := by
    rw [norm_zero]
    exact chartRadius_pos bB w α A γ J
  have b := P.path_integrated x 1 w s₀ p lγ t q₁ q₂ grid hc cells bB
    (trivial n m l) size sm ax
  apply Labelled.mean (bundleParent n m l) b.smooth _
    (P.homotopy_formula x w s₀ p lγ t q₁ q₂ grid hc cells bB size)
  · intro σ hs
    exact P.pathFunction_labelled x w s₀ p lγ t ((abs_of_pos hs.1).trans_le hs.2.le)
      q₁ q₂ grid hc cells bB size slow o
  intro σ hs
  exact (P.path_cost x 1 w s₀ p lγ t ((abs_of_pos hs.1).trans_le hs.2.le) q₁ q₂ grid hc cells bB
    (trivial n m l) size sm ax.le).smooth

theorem cellProfile_labelled (o : ℕ) :
    Labelled (Grid.torus n m l) parentSite (2*α) o
      (flatCellPrice w α A γ J B o) 0 (P.parentCell x) ∅
        (P.cellProfile w α A γ J B D G x ∘ bundleParent n m l) := by
  rw [P.cell_split x w lγ cells]
  have u := P.vertex_labelled x w s₀ p lγ t (σ := 0) (by norm_num)
    q₁ q₂ grid hc cells bB size slow (tensor_bound cells lγ) (slow.trans (flatExponent_le ..)) o
  exact u.add (P.flatPath_labelled x w s₀ p lγ t q₁ q₂ grid hc cells bB size slow o)

theorem parentValue_labelled (o : ℕ) :
    Labelled (Grid.torus n m l) parentSite (2*α) o
      (flatLeadingPrice w α A γ J B o) 0 v ∅
        (fun y => P.parentValue w α A γ J B D G (shiftedParent 1 (bundleParent n m l y)) v) := by
  let S := univ.filter fun x => P.parentCell x = v
  have h (x) (hx : x ∈ S) :
      Labelled (Grid.torus n m l) parentSite (2*α) o
        (flatCellPrice w α A γ J B o) 0 v ∅
          (P.cellProfile w α A γ J B D G x ∘ bundleParent n m l) := by
    rw [← (mem_filter.mp hx).2]
    exact P.cellProfile_labelled x w s₀ p lγ t q₁ q₂ grid hc cells bB size slow o
  exact (Labelled.uniform_sum S h).enlarge
    (mul_le_mul_of_nonneg_right (P.gather_count v) (flatCell_nonneg ..))

end KSVacuum.Haar.Forest.Rect.Mesh
