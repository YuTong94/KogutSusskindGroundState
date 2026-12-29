import KSVacuum.VarianceSymmetryTerminalDegree

/-!
# A global volume bound for all positive orders of the action
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {N M T d k j : ℕ} {α C b ρ δ γ J K c : ℝ}
  {G : Entries} {F : Coefficient d} {g f : Uneven.AxisMap k} {D : Responses g f c}
  {V : Edge N M T → GroupQ}
variable [NeZero N] [NeZero M] [NeZero T]

def correctionPrice (α C : ℝ) :=
  ∑ j ∈ Icc 1 4, ∑ d ∈ Icc 2 (10-2*j), degreePrice α C 2 d

theorem correctionPrice_nonneg (α C : ℝ) : 0 ≤ correctionPrice α C :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

variable (p : 0 < α) (z : 0 < b) (u : b ≤ 1) (s : Series.Admissible G α C)
include p

theorem term_estimate (a : Controlled F α C) (h : Curvature V δ) :
    |Series.term F V| ≤ degreePrice α C δ d * Fintype.card (Vert N M T) := by
  rw [Series.term]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Vert N M T, degreePrice α C δ d := sum_le_sum fun x _ =>
      (a.estimate (root x) p h).trans (le_abs_self _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

include z u s

theorem corrections_bound (V : Edge N M T → GroupQ) :
    |Series.corrections G b V| ≤ correctionPrice α C * Fintype.card (Vert N M T) := by
  rw [Series.corrections,correctionPrice,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul,abs_of_pos (pow_pos z _),sum_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ z.le u)).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  obtain ⟨_,_⟩ := mem_Icc.mp hd
  obtain ⟨_,_⟩ := mem_Icc.mp hj
  exact term_estimate p (s j d (by unfold Local.Listed; omega) (by simp; omega))
    (full_curvature V)

end KSVacuum.Haar.Forest.Rect.Mesh
