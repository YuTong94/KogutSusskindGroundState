import KSVacuum.RegularUpperCompactZone

/-!
# Prices independent of the number of microscopic links
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan
variable {m N l q n j : ℕ} {c x x₀ X y z b u v t : ℝ}

namespace FixedStop

def foot (m : ℕ) (y : ℝ) := y/m

def maxSites (m : ℕ) (y U : ℝ) := U^3 / foot m y ^ 3

def logPrice (m : ℕ) (y U C : ℝ) := C * maxSites m y U * log (2/foot m y)

variable (a : FixedStop m N x y)

theorem above_foot : foot m y ≤ a.b :=
  (div_le_iff₀ (Nat.cast_pos.mpr a.m_pos)).mpr a.above.le

theorem foot_pos (p : 0 < m) (u : 0 < y) : 0 < foot m y := div_pos u (Nat.cast_pos.mpr p)

variable {U C F : ℝ} (hy : 0 < y) (h : 0 ≤ F) (bound : F * a.b^3 ≤ U^3)
include hy h bound

theorem sites : F ≤ maxSites m y U := by
  have f := foot_pos a.m_pos hy
  exact (le_div_iff₀ (pow_pos f 3)).mpr ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ f.le a.above_foot 3) h).trans bound)

theorem price (q : 0 ≤ C) (r : a.b ≤ 1) :
    C * F * log (2/a.b) ≤ logPrice m y U C := by
  have f := foot_pos a.m_pos hy
  have e : 0 ≤ log (2/a.b) := log_nonneg ((one_le_div a.cut.pos).mpr (r.trans one_le_two))
  have i := a.sites hy h bound
  exact mul_le_mul (mul_le_mul_of_nonneg_left i q)
    (log_le_log (div_pos zero_lt_two a.cut.pos)
      (div_le_div_of_nonneg_left zero_le_two f a.above_foot)) e (mul_nonneg q (h.trans i))

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
