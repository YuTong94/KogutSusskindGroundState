import KSVacuum.RegularActionProducts

/-!
# Period-independent Wilson control of any higher classical degree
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
open Series
variable {d : ℕ} {α : ℝ} (I : Slots d)
  {F : Coefficient d} {G : Entries}
variable [NeZero N] [NeZero M] [NeZero T]
variable (p : 0 < α) (b : Curvature U δ) (l : 2 ≤ d) (s : Controlled F α C)

include p b l s

theorem degree_local :
    |evaluate F v U| ≤ Series.cost (α/2) d * δ^(d-2) *
      envelope U (project N M T v) (α/2) * |C| := by
  have u := b.nonneg
  have k := Series.cost_pos (d := d) (half_pos p)
  have e := envelope_nonneg U (project N M T v) (γ := α/2)
  have t := s.absolute v p U
  rw [evaluate,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm t).trans ?_
  refine (t.tsum_le_tsum (fun I => ?_) ((s v).1.mul_left
    (Series.cost (α/2) d * δ^(d-2) * envelope U (project N M T v) (α/2)))).trans ?_
  · rw [contribution,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left (product_reserve U v I p b l)
      (abs_nonneg (F v I))).trans_eq (by ring)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ((s v).2.trans (le_abs_self _)) (by positivity)

def degreeCost (α C : ℝ) (d : ℕ) := 4 * Series.cost (α/2) d * |C| * budget (α/2)

theorem degree_total :
    |Series.term F U| ≤ degreeCost α C d * δ^(d-2) * wilson U := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun x _ => degree_local U (root x) p b l s)).trans_eq ?_)
  simp only [root_projects,← Finset.sum_mul,← Finset.mul_sum,envelope_mass U (half_pos p)]
  unfold degreeCost wilson
  ring

theorem degree_absorb (u : δ ≤ 1) (w : 3 ≤ d) :
    |Series.term F U| ≤ degreeCost α C d * δ * wilson U := by
  have m := Series.cost_pos (d := d) (half_pos p)
  have h : 0 ≤ degreeCost α C d := by
    have := budget_nonneg (γ := α/2)
    unfold degreeCost
    positivity
  apply (degree_total U p b l s).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one b.nonneg u (by omega)) h) (wilson_nonneg U)

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
