import KSVacuum.VarianceRootLabelledPart
import KSVacuum.VarianceRootLabelledInputs
import KSVacuum.VarianceRootCells

/-!
# Retaining the physical root through the complete heat recursion at zero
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

def flatHeatPrice (w : Window k) (α A γ J B : ℝ) (r : ℕ) :=
  heatLayerPrice 8 (multiplicity k) (bulkMultiplicity k) (5*α) (9*α/4)
    (flatInputPrice w α A γ J B (5*α) (r+2*3+1)) 3 3 r

def flatCoefficientPrice (w : Window k) (α A γ J B : ℝ) (r : ℕ) :=
  chainPrice 8 (multiplicity k+9) (9*α/4-2*α) (4*flatHeatPrice w α A γ J B r) 1 3 r

theorem bulk_packed :
    Packed (Grid.torus n m l) P.bulkCell 8 (bulkMultiplicity k) 3 := by
  refine ⟨(Grid.torus_volume n m l).growth,by norm_num,?_,bulkMultiplicity_nonneg k⟩
  intro v
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans (P.rootsAt_count v)
  intro j hj
  simp only [rootsAt,Finset.mem_filter] at hj ⊢
  exact hj

attribute [local irreducible] flatInputPrice bulkMultiplicity
include s₀ p lγ cells bB size t q₁ q₂ grid hc slow

theorem flat_heat (r : ℕ) :
    HeatLayer (Grid.torus n m l) parentSite P.location P.bulkCell (9*α/4)
      r 3 (flatHeatPrice w α A γ J B r)
      (fun y => P.bulkInputs w α A γ J B D G (shiftedParent 1 (bundleParent n m l y)))
      (fun y => P.bulkRootInputs w α A γ J B D G (shiftedParent 1 (bundleParent n m l y))) := by
  have q : ∀ᶠ y in 𝓝 0, P.BulkSplit w α A γ J B D G
      (shiftedParent 1 (bundleParent n m l y)) := by
    filter_upwards [bundleParent_near (n := n) (m := m) (l := l) (α := α) (A := A) (γ := γ)
      (J := J) w bB] with y hy
    exact (P.physical_split _ w s₀ p lγ t q₁ q₂ grid hc cells bB hy size le_rfl).split
  unfold BulkSplit at q
  exact heat_layers (n := r) (d := 3) (by positivity : 0 < 9*α/4) P.free_packed P.bulk_packed q
    (flatInput_nonneg w α A γ J B (5*α) (r+2*3+1)) (by linarith : 2*(9*α/4) < 5*α) le_rfl
    (fun j o _ => P.mixedInput_labelled w s₀ p lγ t q₁ q₂ grid hc cells bB size slow
      (by positivity : 0 < 5*α) (by linarith) _ o j)

attribute [local irreducible] flatHeatPrice

theorem bulkRootCoefficient_labelled (r : ℕ) (ho : o ≤ 3) (j : P.BulkRoot) :
    Labelled (Grid.torus n m l) parentSite (2*α) r (flatCoefficientPrice w α A γ J B r)
      0 (P.bulkCell j) ∅ (fun y =>
        P.bulkRootCoefficient w α A γ J B D G (shiftedParent 1 (bundleParent n m l y)) j o) :=
  (P.flat_heat w s₀ p lγ t q₁ q₂ grid hc cells bB size slow r).parent
    (by positivity : 0 < 2*α) (by linarith) P.mixed_packed ho j

end KSVacuum.Haar.Forest.Rect.Mesh
