import KSVacuum.RegularUpperPressureRounded

/-!
# Pressure scales in fixed and shrinking physical boxes
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {K c m x z b : ℝ}

theorem pressureRadius_le (a : 0 ≤ K) (p : 0 < c)
    (t : 0 < b) (u : b ≤ z) {C : ℝ} (v : 0 ≤ C) (g : log (2/b) ≤ C) :
    pressureRadius K c z ≤ K/c * C / b^3 := by
  have d := t.trans_le u
  have w := (log_le_log (by positivity : 0 < 2/z)
    (div_le_div_of_nonneg_left (by norm_num) t u)).trans g
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w
    (div_nonneg a p.le)) (by positivity : 0 ≤ z^3)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ t.le u _))

def compactPrice (K c m b : ℝ) := K/c * |log (2/(b/m))| / (b/m)^3

theorem pressure_compact (a : 0 ≤ K) (p : 0 < c) (q : 0 < m)
    (t : 0 < b) (u : b/m ≤ z) :
    pressureRadius K c z ≤ compactPrice K c m b :=
  pressureRadius_le a p (div_pos t q) u (abs_nonneg _) (le_abs_self _)

theorem pressure_log (h : 0 < x) (q : 0 < m) (g : 1 ≤ Weak.R x) :
    log (2/(x/(Weak.R x)^2/m)) ≤ (|log (2*m)| + 3) * Weak.R x := by
  have j : 0 < Weak.R x := zero_lt_one.trans_le g
  rw [show 2/(x/(Weak.R x)^2/m) = 2*m * Weak.R x ^ 2 * (1/x) by field_simp,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
  have e : log (1/x) = Weak.R x := rfl
  rw [e]
  push_cast
  linarith only [log_le_self j.le,le_abs_self (log (2*m)),
    le_mul_of_one_le_right (abs_nonneg (log (2*m))) g]

def shrinkingPrice (K c m : ℝ) := K/c * (|log (2*m)| + 3) * m^3

theorem pressure_shrinking (a : 0 ≤ K) (p : 0 < c) (q : 0 < m)
    (h : 0 < x) (g : 1 ≤ Weak.R x) (u : x/(Weak.R x)^2/m ≤ z) :
    pressureRadius K c z ≤ shrinkingPrice K c m * Weak.R x ^ 7 / x^3 := by
  have j : 0 < Weak.R x := zero_lt_one.trans_le g
  refine (pressureRadius_le a p (by positivity) u (by positivity) (pressure_log h q g)).trans_eq ?_
  unfold shrinkingPrice
  field_simp

end KSVacuum.Haar.Forest.Rect.Mesh
