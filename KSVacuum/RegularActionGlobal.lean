import KSVacuum.RegularActionNeighbors

/-!
# Quadratic lower bound uniform in all three periods
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Finset Real
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T : ℕ} (U : Edge N M T → GroupQ)
  (v y : Energy.Lattice) (e : Index) (i a : Fin 3)
variable {r R : ℕ} {δ C : ℝ}
variable {k : ℕ} {g f : Uneven.AxisMap k} {c γ J K : ℝ} {D : Responses g f c}
open Folding
variable [NeZero N] [NeZero M] [NeZero T]
variable {X Y : ℕ} {B β : ℝ} (p : g.Repeats N X) (q : f.Repeats M Y)
  (j : CompleteGrid g f c B β) (hc : 0 < c) (s : Assignment D γ J K)
  (l : 0 < γ) (k₀ : 0 ≤ K) (b : Curvature U δ) (m : δ < Chart.width / 4)

def frameCost (γ J K : ℝ) := 72900*K*J*angleCost γ*budget (γ/2)

def strength (K : ℝ) := (12150*K)⁻¹

theorem strength_pos (w : 0 < K) : 0 < strength K := by unfold strength; positivity

include p q j hc s l b m

include k₀ in
theorem trace_sum :
    wilson U ≤ 6075*K * classicalPart D U + frameCost γ J K * δ^2 * wilson U := by
  have e := sum_le_sum (s := univ) (fun (x : Vert N M T) _ =>
    local_estimate U (root x) s l k₀ b m)
  simp only [root_projects,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,
    patches_total U p q j hc,reserve_mass U l] at e
  unfold wilson frameCost
  linarith only [e]

theorem quadratic_lower (a : 0 < K) (z : frameCost γ J K * δ^2 ≤ 1/2) :
    strength K * wilson U ≤ classicalPart D U := by
  rw [strength,inv_mul_le_iff₀ (by positivity : 0 < 12150*K)]
  linarith only [trace_sum U p q j hc s l a.le b m,
    mul_le_mul_of_nonneg_right z (wilson_nonneg U)]

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
