import KSVacuum.VarianceRootChart
import KSVacuum.VarianceRootCount

/-!
# Marked summability for physical transformed inputs and linked coefficients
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

def rootField (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (j : ℕ) (t : P.BulkRoot) :=
  Perturbed.Variance.Roots.part (P.bulkInputs w α A γ J B D G V)
    (P.bulkRootInputs w α A γ J B D G V t) j

def coefficientPrice (w : Window k) (α A γ J B : ℝ) :=
  4 * perRoot (multiplicity k*8) (rootRate w α A γ J B) (rootPrice w α A γ J B)
    (bulkMultiplicity k) 3 2

attribute [local irreducible] rootRate rootPrice bulkMultiplicity perRoot

namespace BulkRoots
variable {P V w}
variable (a : P.BulkRoots w α A γ J B D G V)
include a

theorem coefficients (j : ℕ) :
    P.bulkCoefficient w α A γ J B D G V j =
      ∑ t, P.bulkRootCoefficient w α A γ J B D G V t j :=
  BulkSplit.coefficients P V w a.split j

theorem values (z : ℝ) :
    P.cubicValue w α A γ J B D G V z = ∑ t, P.bulkRootValue w α A γ J B D G V t z :=
  BulkSplit.values P V w a.split z

theorem input_marked (j : ℕ) (hr : r ≤ 8) :
    Marked P.scalarGrid (2*(rootRate w α A γ J B/8))
      (bulkMultiplicity k * rootPrice w α A γ J B *
        pinCost (r+1) (multiplicity k*8) (2*(rootRate w α A γ J B/8)) 3)
      (Perturbed.Variance.Roots.amplitude (r := r) P.bulkRootLabel
        (fun t => P.bulkRootInputs w α A γ J B D G V t j) u) :=
  P.bulk_root_count.marked (P.volume 0).2 (by positivity) a.decay
    (bulkMultiplicity_nonneg k) a.price (fun t => a.localized u t j) hr

theorem field_test (t : P.BulkRoot) {j : ℕ} (hj : j ≤ 3) :
    Test u 2 (attenuate P.scalarGrid (decayRate (rootRate w α A γ J B)) (P.bulkRootLabel t))
      (coefficientPrice w α A γ J B) (P.rootField w α A γ J B D G V j t) :=
  Split.estimated_part (n := 2) (P.volume 0).2 (by positivity) a.decay a.split
    P.bulk_root_count (bulkMultiplicity_nonneg k) a.price (fun t i _ => a.localized u t i) t hj

theorem coefficient {j : ℕ} (hj : j ≤ 3) (t : P.BulkRoot) :
    |P.bulkRootCoefficient w α A γ J B D G V t j| ≤ coefficientPrice w α A γ J B :=
  (a.field_test 0 t hj).value

theorem field_marked {j : ℕ} (hj : j ≤ 3) (hr : r ≤ 2) :
    Marked P.scalarGrid (2*(decayRate (rootRate w α A γ J B)/8))
      (bulkMultiplicity k * coefficientPrice w α A γ J B *
        pinCost (r+1) (multiplicity k*8) (2*(decayRate (rootRate w α A γ J B)/8)) 3)
      (Perturbed.Variance.Roots.amplitude (r := r) P.bulkRootLabel (P.rootField w α A γ J B D G V j) u) :=
  Split.marked (n := 2) (P.volume 0).2 (by positivity) a.decay a.split P.bulk_root_count
    (bulkMultiplicity_nonneg k) a.price (fun t i _ => a.localized u t i) hj hr

end BulkRoots

end KSVacuum.Haar.Forest.Rect.Mesh
