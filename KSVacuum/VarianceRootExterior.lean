import KSVacuum.VarianceRootExteriorInputs
import KSVacuum.VarianceRootExteriorSplit
import KSVacuum.VarianceRootCells

/-!
# Uniform exterior stability of all four positive-order parent coefficients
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
variable (W : Edge n m l → GroupQ) {S : ℕ}
  (eW : Curvature W δ)
  (a : Agree v S V W)

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
  influenceRate saddleChangeCost rowCost eleven variationBound
attribute [local irreducible] rootRate rootPrice rawPrice stationaryExteriorRate
  pullChangeCost pullChangeRate comparisonRadius

def parentExteriorRate (w : Window k) (α A γ J B : ℝ) :=
  contractedRate (exteriorInputRate w α A γ J B)

def rootExteriorCost (w : Window k) (α A γ J B : ℝ) :=
  contractedCost (multiplicity k*8) (rootRate w α A γ J B/4/4/4)
    (interiorPrice (multiplicity k*8) (rootRate w α A γ J B) (rootPrice w α A γ J B)
      (bulkMultiplicity k) 3)
    (exteriorInputCost w α A γ J B) (bulkMultiplicity k) (exteriorRadius w α A γ J B) 3

def parentExteriorCost (w : Window k) (α A γ J B : ℝ) :=
  bulkMultiplicity k * rootExteriorCost w α A γ J B

attribute [local irreducible] contractedRate contractedCost bulkMultiplicity exteriorInputCost
  exteriorRadius interiorPrice

theorem rootExteriorCost_nonneg (w : Window k) (α A γ J B : ℝ) :
    0 ≤ rootExteriorCost w α A γ J B :=
  contracted_nonneg (exterior_input_nonneg ..) ..

theorem parentExteriorCost_nonneg (w : Window k) (α A γ J B : ℝ) :
    0 ≤ parentExteriorCost w α A γ J B :=
  mul_nonneg (bulkMultiplicity_nonneg _) (rootExteriorCost_nonneg ..)

include s₀ p lγ t q₁ q₂ grid hc cells bB size

include b₀ small eW a in
theorem bulkRoot_exterior (j : P.BulkRoot) (ho : o ≤ 3) :
    |P.bulkRootCoefficient w α A γ J B D G V j o - P.bulkRootCoefficient w α A γ J B D G W j o| ≤
      rootExteriorCost w α A γ J B *
        depthWeight P.scalarGrid (parentExteriorRate w α A γ J B) (P.representative v) S
          (P.bulkRootLabel j) := by
  have q := P.exterior_inputs v V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small W eW a
  have z₁ := P.physical_split V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small
  have z₂ := P.physical_split W w s₀ p lγ t q₁ q₂ grid hc cells bB eW size small
  have z := Split.comparison z₁.decay (P.volume 0).2 (by positivity) z₁.price P.bulk_root_count
    (bulkMultiplicity_nonneg k) z₁.split z₂.split z₁.localized z₂.localized
  exact z.final_part q.2.1 (min_le_right ..) q.1 (exterior_input_nonneg ..)
    (fun j r _ => q.2.2 j r) j ho

include P in
theorem parentExteriorRate_pos : 0 < parentExteriorRate w α A γ J B := by
  have b := trivial n m l
  have e := (curvatureLimit_pos bB w α A γ J).le
  have z := P.exterior_inputs 0 1 w s₀ p lγ t q₁ q₂ grid hc cells bB b size e 1 b
    (S := 0) (fun _ _ => rfl)
  exact contracted_pos z.2.1

theorem parentCoefficient_exterior (ho : o ≤ 3) :
    ∀ v S V W, Curvature V (curvatureLimit w α A γ J B) →
      Curvature W (curvatureLimit w α A γ J B) → Agree v S V W →
      |P.parentCoefficient w α A γ J B D G V o v - P.parentCoefficient w α A γ J B D G W o v| ≤
        parentExteriorCost w α A γ J B * exp (-(parentExteriorRate w α A γ J B*S)) := by
  intro v S V W eV eW h
  let μ := parentExteriorRate w α A γ J B
  have u (j : P.BulkRoot) (hj : j ∈ P.rootsAt v) :
      |P.bulkRootCoefficient w α A γ J B D G V j o - P.bulkRootCoefficient w α A γ J B D G W j o| ≤
        rootExteriorCost w α A γ J B * exp (-(μ*S)) := by
    have e : P.scalarGrid.dist (P.representative v) (P.bulkRootLabel j) = 0 := by
      have e := P.rootsAt_distance v hj
      unfold Hessian.Grid.d at e
      exact_mod_cast e
    apply (P.bulkRoot_exterior v V w s₀ p lγ t q₁ q₂ grid hc cells bB eV size le_rfl W eW h j ho).trans_eq
    rw [depth_local e,neg_mul]
  unfold parentCoefficient cellField
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum u).trans
  rw [sum_const,nsmul_eq_mul,parentExteriorCost,mul_assoc (bulkMultiplicity k)]
  exact mul_le_mul_of_nonneg_right (P.rootsAt_count v)
    (mul_nonneg (rootExteriorCost_nonneg ..) (exp_pos _).le)

end KSVacuum.Haar.Forest.Rect.Mesh
