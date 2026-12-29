import KSVacuum.VarianceRootBulk
import KSVacuum.VarianceRootMarked

/-!
# Uniform multiplicity of physical roots at every scalar site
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
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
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

def bulkMultiplicity (k : ℕ) :=
  (cellCost k 1 + (price 8 (2*1) 3 + 3*cellCost k 1)) + 3*cellCost k 1

theorem bulkMultiplicity_nonneg (k : ℕ) : 0 ≤ bulkMultiplicity k := by
  have a := price_nonneg (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (0:ℝ) < 2*1) 3
  have b : 0 ≤ cellCost k 1 := mul_nonneg (by positivity) a
  unfold bulkMultiplicity
  positivity

theorem bulk_root_shell (i : P.Scalar) :
    ∑ a, exp (-1*P.scalarGrid.d (P.bulkRootLabel a) i) ≤ bulkMultiplicity k := by
  have e (s : P.Residual) : P.scalarGrid.d (s,0) i = (P.siteDist (P.address s) i : ℝ) := rfl
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [bulkRootLabel,Perturbed.Variance.Roots.place,Sum.elim_inl,Sum.elim_inr,
    rawLabel,rawCell,P.representative_distance,e]
  exact add_le_add (add_le_add (P.root_sum zero_lt_one i) (P.haar_shell zero_lt_one i))
    (P.free_sum zero_lt_one i)

theorem bulk_root_count : Occupancy P.bulkRootLabel (bulkMultiplicity k) := by
  intro i
  let F (a : P.BulkRoot) := exp (-1*P.scalarGrid.d (P.bulkRootLabel a) i)
  let S := univ.filter (fun a => P.bulkRootLabel a = i)
  calc
    _ = ∑ _a ∈ S, (1:ℝ) := by simp [S]
    _ = ∑ a ∈ S, F a := by
      apply sum_congr rfl
      intro a ha
      simp only [F,(mem_filter.mp ha).2,Grid.zero,mul_zero,exp_zero]
    _ ≤ ∑ a, F a := sum_le_univ_sum_of_nonneg fun _ => (exp_pos _).le
    _ ≤ _ := P.bulk_root_shell i

theorem bulk_root_card :
    (Fintype.card P.BulkRoot : ℝ) ≤ Fintype.card P.Scalar * bulkMultiplicity k := by
  have h := group_sites P.bulkRootLabel (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  rw [h]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => P.bulk_root_count i))

end KSVacuum.Haar.Forest.Rect.Mesh
