import KSVacuum.VarianceSymmetryTerminalDegree

/-!
# The terminal action differs from its assigned positive quadratic by order 47/100 per site
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {N M T j d : ℕ} {α C b ρ : ℝ} {V : Edge N M T → GroupQ}
  {G : Entries} {F : Coefficient d}

def terminalPrice (α C ρ : ℝ) :=
  (∑ r ∈ Icc 3 10, degreePrice α C ρ r) +
  ∑ i ∈ Icc 1 4, ∑ r ∈ Icc 2 (10-2*i), degreePrice α C ρ r

theorem terminalPrice_nonneg (α C ρ : ℝ) : 0 ≤ terminalPrice α C ρ :=
  add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

variable [NeZero N] [NeZero M] [NeZero T]
variable (h : Round V (threshold ρ b)) (p : 0 < α) (z : 0 < b) (u : b ≤ 1)
  (s : Series.Admissible G α C)
include h p z u s

theorem terminal_higher :
    |b⁻¹ * higher G V| ≤ (∑ r ∈ Icc 3 10, degreePrice α C ρ r) *
      Fintype.card (Vert N M T) * b^((47:ℝ)/100) := by
  rw [higher,mul_sum,sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  obtain ⟨x,y⟩ := mem_Icc.mp hr
  have t := terminal_degree h p z u s (j := 0) (d := r)
    (by unfold Local.Listed; omega) (by simp; omega)
  simpa only [Nat.cast_zero,zero_sub,rpow_neg_one] using t

theorem terminal_corrections :
    |corrections G b V| ≤ (∑ i ∈ Icc 1 4, ∑ r ∈ Icc 2 (10-2*i), degreePrice α C ρ r) *
      Fintype.card (Vert N M T) * b^((47:ℝ)/100) := by
  rw [corrections,sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [mul_sum,sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  obtain ⟨x,y⟩ := mem_Icc.mp hj
  obtain ⟨v,w⟩ := mem_Icc.mp hr
  have t := terminal_degree h p z u s (j := j) (d := r)
    (by unfold Local.Listed; omega) (by simp; omega)
  rwa [← rpow_natCast b (j-1),Nat.cast_sub x,Nat.cast_one]

/-- The quadratic term is evaluated on the tree data by the same responses
as in the finite-order action. The bound allows arbitrary rectangular periods. -/
theorem terminal_action {k : ℕ} {g f : Uneven.AxisMap k} {c : ℝ} (D : Responses g f c) :
    |Series.action D G b V - b⁻¹ * classicalPart D V| ≤
      terminalPrice α C ρ * Fintype.card (Vert N M T) * b^((47:ℝ)/100) := by
  have e : Series.action D G b V - b⁻¹ * classicalPart D V =
      b⁻¹ * higher G V + corrections G b V := by
    unfold Series.action classicalEnergy
    ring
  rw [e,terminalPrice,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (terminal_higher h p z u s)
    (terminal_corrections h p z u s))

end KSVacuum.Haar.Forest.Rect.Mesh
