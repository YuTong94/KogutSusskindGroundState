import KSVacuum.VarianceRootCells

/-!
# Parent cell coefficients with any marked direction fixed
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

def cellPrice (w : Window k) (α A γ J B : ℝ) :=
  bulkMultiplicity k * coefficientPrice w α A γ J B

theorem representative_occupancy : Occupancy P.representative 1 := by
  intro i
  have y : Function.Injective P.representative := Function.LeftInverse.injective
    (show Function.LeftInverse P.location P.representative from fun v => P.representative_location v)
  have e : (univ.filter (fun v => P.representative v = i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv z hz
    exact y ((mem_filter.mp hv).2.trans (mem_filter.mp hz).2.symm)
  exact_mod_cast e

attribute [local irreducible] rootRate rootPrice bulkMultiplicity perRoot coefficientPrice

namespace BulkRoots
variable {P V w}
variable (a : P.BulkRoots w α A γ J B D G V)
include a

theorem coefficient_nonneg : 0 ≤ coefficientPrice w α A γ J B :=
  (a.field_test 0 (.inl (.inl 0)) (by decide : 0 ≤ 3)).pos

theorem cell_test {j : ℕ} (hj : j ≤ 3) :
    Test u 2 (attenuate P.scalarGrid (decayRate (rootRate w α A γ J B)) (P.representative v))
      (cellPrice w α A γ J B) (P.cellField w α A γ J B D G V j v) := by
  have e : 0 < decayRate (rootRate w α A γ J B) := by
    have := a.decay
    unfold decayRate
    positivity
  have h (t : P.BulkRoot) :=
    (a.field_test u t hj).move e.le (P.representative v)
  have y (t : P.BulkRoot) (ht : t ∈ P.rootsAt v) :
      Test u 2 (attenuate P.scalarGrid (decayRate (rootRate w α A γ J B)) (P.representative v))
        (coefficientPrice w α A γ J B) (P.rootField w α A γ J B D G V j t) := by
    simpa only [P.rootsAt_distance v ht,mul_zero,exp_zero,mul_one] using h t
  exact (finite_root (S := P.rootsAt v) (F := P.rootField w α A γ J B D G V j) y).weaken
    le_rfl le_rfl (mul_le_mul_of_nonneg_right (P.rootsAt_count v) a.coefficient_nonneg)

theorem parent_bound {j : ℕ} (hj : j ≤ 3) :
    |P.parentCoefficient w α A γ J B D G V j v| ≤ cellPrice w α A γ J B :=
  (a.cell_test v 0 hj).value

theorem cell_marked {j : ℕ} (hj : j ≤ 3) (hr : r ≤ 2) :
    Marked P.scalarGrid (2*(decayRate (rootRate w α A γ J B)/8))
      (cellPrice w α A γ J B * pinCost (r+1) (multiplicity k*8)
        (2*(decayRate (rootRate w α A γ J B)/8)) 3)
      (Perturbed.Variance.Roots.amplitude (r := r) P.representative (P.cellField w α A γ J B D G V j) u) := by
  have e : 0 < decayRate (rootRate w α A γ J B) := by
    have := a.decay
    unfold decayRate
    positivity
  have c : 0 ≤ cellPrice w α A γ J B := mul_nonneg (bulkMultiplicity_nonneg k) a.coefficient_nonneg
  have l := P.representative_occupancy.marked (P.volume 0).2 (by positivity) e
    zero_le_one c (F := P.cellField w α A γ J B D G V j) (fun v => a.cell_test v u hj) hr
  rwa [one_mul] at l

end BulkRoots

end KSVacuum.Haar.Forest.Rect.Mesh
