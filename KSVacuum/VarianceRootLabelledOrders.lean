import KSVacuum.VarianceRootLabelledPhysicalLayers
import KSVacuum.VarianceRootLabelledLeading

/-!
# Uniform parent-site estimates at the same rate for the classical and positive orders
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
open Uneven.Slab.Elliptic.Exhaustion hiding origin

def flatOrderPrice (w : Window k) (α A γ J B : ℝ) (o r : ℕ) :=
  if o = 0 then flatLeadingPrice w α A γ J B r
  else bulkMultiplicity k * flatCoefficientPrice w α A γ J B r

attribute [local irreducible] flatCoefficientPrice flatLeadingPrice bulkMultiplicity

include s₀ p lγ cells bB size t q₁ q₂ grid hc slow

theorem parentCoefficient_labelled (r : ℕ) (ho : o ≤ 3) :
    Labelled (Grid.torus n m l) parentSite (2*α) r
      (bulkMultiplicity k * flatCoefficientPrice w α A γ J B r) 0 v ∅
      (fun y => P.parentCoefficient w α A γ J B D G
        (shiftedParent 1 (bundleParent n m l y)) o v) := by
  have d := P.bulkRootCoefficient_labelled w s₀ p lγ t q₁ q₂ grid hc cells bB size slow r ho
  have b := (d (.inl (.inl 0))).price
  apply Labelled.enlarge _ (mul_le_mul_of_nonneg_right (P.rootsAt_count v) b)
  apply Labelled.uniform_sum (F := fun j y => P.bulkRootCoefficient w α A γ J B D G
    (shiftedParent 1 (bundleParent n m l y)) j o) (P.rootsAt v)
  intro j hj
  have e : P.bulkCell j = v := (mem_filter.mp hj).2
  rw [← e]
  exact d j

theorem orderChart_labelled (v : Energy.Lattice) (ho : o ≤ 4) (r : ℕ) :
    Labelled (Grid.torus n m l) parentSite (2*α) r (flatOrderPrice w α A γ J B o r)
      0 (project n m l v) ∅ (P.orderChart w α A γ J B D G o v ∘ bundleParent n m l) := by
  cases o with
  | zero =>
    rw [flatOrderPrice,ite_eq_left rfl]
    exact P.parentValue_labelled (project n m l v) w s₀ p lγ t q₁ q₂ grid hc cells bB size slow r
  | succ o =>
    rw [flatOrderPrice,ite_eq_right (by omega)]
    exact P.parentCoefficient_labelled (project n m l v) w s₀ p lγ t q₁ q₂ grid hc cells bB
      size slow r (by omega : o ≤ 3)

end KSVacuum.Haar.Forest.Rect.Mesh
