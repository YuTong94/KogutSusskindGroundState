import KSVacuum.VarianceRootRows
import KSVacuum.RectHomotopyCells

/-!
# Only the single original vertex survives at the first changed coupling order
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

/-- The untwisted row of order `o+1` evaluated at the classical minimizer. The
placeholder `H` may be varied independently of the choice of saddle. -/
def directRow (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G H : Entries) (V : Edge n m l → GroupQ) (o : ℕ) (x : Vert N M T) :=
  P.interactionRoot w H V (o+1) x (P.saddle w α A γ J B D G 1 V)

def directCell (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G H : Entries) (V : Edge n m l → GroupQ) (o : ℕ) :=
  P.gather (P.directRow w α A γ J B D G H V o)

def directRoot (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G H : Entries) (V : Edge n m l → GroupQ) (o : ℕ) : P.BulkRoot → ℝ :=
  Sum.elim (Sum.elim (P.directRow w α A γ J B D G H V o) (fun _ => 0)) (fun _ => 0)

theorem direct_gather (α A γ J B : ℝ) (D : Responses g f c) (G F : Entries) (o : ℕ) :
    ∑ t ∈ P.rootsAt v, P.directRoot w α A γ J B D G F V o t =
      P.directCell w α A γ J B D G F V o v := by
  unfold directCell gather rootsAt
  rw [sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type,sum_filter]
  simp only [directRoot,Sum.elim_inl,Sum.elim_inr,ite_self,sum_const_zero,add_zero,
    P.bulk_cell_child]

variable (a : RowsThrough o G F) (ho : o ≤ 3)
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth

include s₀ p lγ cells bB b₀ small q₁ q₂ t grid hc size a ho

theorem root_row_difference (i : P.BulkRoot) :
    P.bulkRootCoefficient w α A γ J B D G V i o - P.bulkRootCoefficient w α A γ J B D F V i o =
      P.directRoot w α A γ J B D G G V o i - P.directRoot w α A γ J B D G F V o i := by
  have q := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  have e := P.root_difference V w a α A γ J B D i 0
  apply e.trans
  unfold bulkRootInputs
  rw [← P.rows_classical V w a 1 D,
    pull_zero q (free_pos bB w α A γ J) (cube_limit ..),
    pull_zero q (free_pos bB w α A γ J) (cube_limit ..)]
  rcases i with (x | h) | i
  · simp only [directRoot,directRow,Perturbed.Variance.Roots.branch,rawTerm,Sum.elim_inl,ite_eq_left ho,
      Coordinates.shifted,add_zero,saddle,stationaryAt]
  · simp only [directRoot,Perturbed.Variance.Roots.branch,rawTerm,Sum.elim_inl,Sum.elim_inr,sub_self]
  simp only [directRoot,Perturbed.Variance.Roots.branch,Sum.elim_inr,sub_self]

theorem parent_row_difference :
    P.parentCoefficient w α A γ J B D G V o v - P.parentCoefficient w α A γ J B D F V o v =
      P.directCell w α A γ J B D G G V o v - P.directCell w α A γ J B D G F V o v := by
  rw [← P.direct_gather,← P.direct_gather]
  unfold parentCoefficient cellField
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ =>
    P.root_row_difference V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small a ho i

end KSVacuum.Haar.Forest.Rect.Mesh
