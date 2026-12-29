import KSVacuum.VarianceRootPhysical

/-!
# Gathering the lower and chart summands into their parent cells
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

def bulkCell (a : P.BulkRoot) : Vert n m l := P.location (P.bulkRootLabel a)

def rootsAt (v : Vert n m l) : Finset P.BulkRoot := univ.filter fun a => P.bulkCell a = v

theorem bulk_cell_child : P.bulkCell (.inl (.inl x)) = P.parentCell x :=
  P.representative_location _

theorem bulk_cell_star : P.bulkCell (.inl (.inr (.inl s))) = s.val :=
  P.representative_location _

theorem bulk_cell_haar : P.bulkCell (.inl (.inr (.inr e))) = P.address e :=
  P.representative_location _

theorem bulk_cell_chart : P.bulkCell (.inr e) = P.address e := rfl

theorem rootsAt_distance {a : P.BulkRoot} (h : a ∈ P.rootsAt v) :
    P.scalarGrid.d (P.representative v) (P.bulkRootLabel a) = 0 := by
  have j : P.location (P.bulkRootLabel a) = v := (mem_filter.mp h).2
  change (Grid.torus n m l).d (P.location (P.representative v)) (P.location (P.bulkRootLabel a)) = _
  rw [P.representative_location,j,Grid.zero]

theorem rootsAt_count :
    ((P.rootsAt v).card : ℝ) ≤ bulkMultiplicity k := by
  let F (a : P.BulkRoot) := exp (-1*P.scalarGrid.d (P.bulkRootLabel a) (P.representative v))
  calc
    _ = ∑ _a ∈ P.rootsAt v, (1:ℝ) := by simp
    _ = ∑ a ∈ P.rootsAt v, F a := by
      apply sum_congr rfl
      intro a ha
      simp only [F,P.scalarGrid.flip (P.bulkRootLabel a) _,P.rootsAt_distance v ha,
        mul_zero,exp_zero]
    _ ≤ ∑ a, F a := sum_le_univ_sum_of_nonneg fun _ => (exp_pos _).le
    _ ≤ _ := P.bulk_root_shell (P.representative v)

def cellField (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (j : ℕ) (v : Vert n m l) (u : P.Scalar → ℝ) :=
  ∑ t ∈ P.rootsAt v, P.rootField w α A γ J B D G V j t u

def parentCoefficient (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (j : ℕ) (v : Vert n m l) :=
  P.cellField w α A γ J B D G V j v 0

def parentCubic (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (z : ℝ) (v : Vert n m l) :=
  ∑ j ∈ range 4, z^j * P.parentCoefficient w α A γ J B D G V j v

attribute [local irreducible] rootRate rootPrice bulkMultiplicity perRoot coefficientPrice

namespace BulkRoots
variable {P V w}
variable (a : P.BulkRoots w α A γ J B D G V)
include a

theorem parent_coefficient (j : ℕ) :
    P.bulkCoefficient w α A γ J B D G V j = ∑ v, P.parentCoefficient w α A γ J B D G V j v := by
  rw [a.coefficients j]
  exact (sum_fiberwise univ P.bulkCell
    (fun t => P.bulkRootCoefficient w α A γ J B D G V t j)).symm

theorem parent_cubic (z : ℝ) :
    P.cubicValue w α A γ J B D G V z = ∑ v, P.parentCubic w α A γ J B D G V z v := by
  unfold cubicValue parentCubic
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← mul_sum,a.parent_coefficient j]

end BulkRoots

end KSVacuum.Haar.Forest.Rect.Mesh
