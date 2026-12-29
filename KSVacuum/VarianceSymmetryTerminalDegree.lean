import KSVacuum.RectMarginRatio
import KSVacuum.RectTensorList

/-!
# Terminal power counting for each actual rooted tensor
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

def degreePrice (α C ρ : ℝ) (d : ℕ) := |Series.cost α d * ρ^d * C|

theorem terminal_exponent (l : Local.Listed j d) (a : (j,d) ≠ (0,2)) :
    (47:ℝ)/100 ≤ (j:ℝ)-1 + Weak.η*d := by
  have t := l.1
  unfold Weak.η
  by_cases h : j = 0
  · subst j
    have e : d ≠ 2 := fun x => a (by rw [x])
    have y : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    push_cast
    linarith
  have y : (2:ℝ) ≤ d := by exact_mod_cast t
  have x : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  linarith

variable (h : Round V (threshold ρ b)) (p : 0 < α) (z : 0 < b) (u : b ≤ 1)
include h p z

theorem terminal_rooted (t : Controlled F α C) (j : ℕ) (v : Energy.Lattice) :
    |b^((j:ℝ)-1) * evaluate F v V| ≤
      degreePrice α C ρ d * b^((j:ℝ)-1 + Weak.η*d) := by
  rw [abs_mul,abs_of_pos (rpow_pos_of_pos z _)]
  refine (mul_le_mul_of_nonneg_left (t.estimate v p h.chordal) (rpow_pos_of_pos z _).le).trans ?_
  rw [threshold,mul_pow,← rpow_mul_natCast z.le,rpow_add z]
  calc
    _ = (Series.cost α d * ρ^d * C) * (b^((j:ℝ)-1) * b^(Weak.η*(d:ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

variable [NeZero N] [NeZero M] [NeZero T]
include u

theorem terminal_degree (s : Series.Admissible G α C)
    (l : Local.Listed j d) (a : (j,d) ≠ (0,2)) :
    |b^((j:ℝ)-1) * Series.term (G j d) V| ≤
      degreePrice α C ρ d * Fintype.card (Vert N M T) * b^((47:ℝ)/100) := by
  rw [Series.term,mul_sum]
  calc
    _ ≤ ∑ _ : Vert N M T, degreePrice α C ρ d * b^((47:ℝ)/100) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (terminal_rooted h p z (s j d l a) j (root i)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_ge z u (terminal_exponent l a)) (abs_nonneg _)
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      ring

end KSVacuum.Haar.Forest.Rect.Mesh
