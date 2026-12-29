import KSVacuum.RegularUpperCompactFloor
import KSVacuum.ActionMass
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A uniform strict factor, taper cost, and spare Haar radius
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan
variable {m N l q n j : ℕ} {c x x₀ X y z b u v t : ℝ}

namespace FixedStop
variable {ρ C : ℝ}

/-- This factor is chosen after the frame constant, before the terminal cutoff. -/
def strict (C : ℝ) := min 1 (1/(2*π*(1+288*C^2)))

theorem strict_pos (C : ℝ) : 0 < strict C := by unfold strict;positivity

theorem strict_le (C : ℝ) : strict C ≤ 1 := min_le_left _ _

theorem taper_cost (p : 0 < b) (q : b ≤ 1) (t : 0 < ρ) (g : ρ ≤ strict C) :
    threshold ρ b + 72*(C/cells (threshold ρ b))^2 ≤ threshold 1 b / (2*π) := by
  have e := (angle_scaled p q t (g.trans (strict_le C))).2.trans (angle_bounds p q).2
  have f := frame_cost (threshold_pos t p) e C
  have u : ρ ≤ 1/(2*π*(1+288*C^2)) := g.trans (min_le_right _ _)
  have w := (le_div_iff₀ (by positivity : 0 < 2*π*(1+288*C^2))).mp u
  have v : (1+288*C^2)*ρ ≤ 1/(2*π) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [w])
  have s := mul_le_mul_of_nonneg_right v (threshold_pos zero_lt_one p).le
  rw [one_div,inv_mul_eq_div] at s
  rw [show threshold ρ b = ρ * threshold 1 b by rw [threshold,threshold,one_mul]] at f ⊢
  linarith only [f,s]

def spare (m : ℕ) (y : ℝ) := √(foot m y / (8*π))

def bill (m : ℕ) (y U : ℝ) :=
  (3*maxSites m y U) * |log ((spare m y^2/4)^4)|

theorem spare_pos (h : 0 < m) (p : 0 < y) : 0 < spare m y :=
  sqrt_pos.mpr (div_pos (foot_pos h p) (by positivity))

theorem charge {i : ℕ} {U : ℝ} (u : (i:ℝ) ≤ 3*maxSites m y U) :
    Haar.boxLoss (spare m y) i ≤ bill m y U := by
  rw [Haar.boxLoss,bill,neg_mul,← mul_neg]
  exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right u (abs_nonneg _))

variable (a : FixedStop m N x y) (p : 0 < y) (qy : y ≤ 1)
include a p qy

omit p in
theorem spare_le : spare m y ≤ 1 := by
  apply (sqrt_le_left zero_le_one).mpr
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [a.above_foot,a.cut.le,qy,Real.pi_gt_three]

theorem frame_budget (t : 0 < ρ) (g : ρ ≤ strict C) :
    threshold ρ a.b + 72*(C/cells (threshold ρ a.b))^2 + 4*spare m y^2 ≤
      threshold 1 a.b / π := by
  have e := a.cut.le.trans qy
  have z := a.above_foot.trans (angle_bounds a.cut.pos e).1
  have v : 4*spare m y^2 ≤ threshold 1 a.b / (2*π) := by
    rw [spare,sq_sqrt (div_nonneg (foot_pos a.m_pos p).le (by positivity))]
    calc
      _ = foot m y / (2*π) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right z (by positivity)
  exact (add_le_add (taper_cost a.cut.pos e t g) v).trans_eq (by field_simp; ring)

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
